-- Prove2me | solution 1 for FirstHitGateCount.minimum_binary_gate_count
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:35:53.746369+00:00
-- url     : https://prove2.me/submissions/cec58550-b4be-40f8-b5fb-3bf7bb84da76

import Definitions.hex_1b.hex_2c.Def_B66P0903
open FirstHitGateCount

private def Supports {A : Type} (S : Finset A) (f : (A → Bool) → Bool) :=
  ∀ u v, (∀ i ∈ S, u i = v i) → f u = f v

private theorem dependency {A : Type} (t : Net A) :
    ∃ S : Finset A, S.card ≤ gates t + 1 ∧ Supports S (value t) := by
  classical
  induction t with
  | out a => exact ⟨{a},by simp [gates],by intro u v h; exact h a (by simp)⟩
  | lit bit t ih =>
    obtain ⟨S,hs,dep⟩ := ih
    refine ⟨S.eraseNone,S.card_eraseNone_le.trans hs,?_⟩
    intro u v h; apply dep; intro i hi; cases i with
    | none => rfl
    | some i => exact h _ (Finset.mem_eraseNone.mpr hi)
  | neg a t ih =>
    obtain ⟨S,hs,dep⟩ := ih
    by_cases hn : none ∈ S
    · refine ⟨insert a S.eraseNone,?_,?_⟩
      · have h := Finset.card_insert_le a S.eraseNone; rw [Finset.card_eraseNone_of_mem hn] at h; have := Finset.card_pos.mpr ⟨_,hn⟩; change _ ≤ gates t+1; omega
      · intro u v h; apply dep; intro i hi; cases i with
        | none => exact congrArg Bool.not (h a (by simp))
        | some i => exact h i (Finset.mem_insert_of_mem (Finset.mem_eraseNone.mpr hi))
    · refine ⟨S.eraseNone,S.card_eraseNone_le.trans hs,?_⟩
      intro u v h; apply dep; intro i hi; cases i with
      | none => contradiction
      | some i => exact h _ (Finset.mem_eraseNone.mpr hi)
  | bin op a b t ih =>
    obtain ⟨S,hs,dep⟩ := ih
    by_cases hn : none ∈ S
    · refine ⟨insert a (insert b S.eraseNone),?_,?_⟩
      · have h1 := Finset.card_insert_le b S.eraseNone; have h2 := Finset.card_insert_le a (insert b S.eraseNone); rw [Finset.card_eraseNone_of_mem hn] at h1; have := Finset.card_pos.mpr ⟨_,hn⟩; change _ ≤ gates t+1+1; omega
      · intro u v h; apply dep; intro i hi; cases i with
        | none => change op (u a) (u b) = op (v a) (v b); rw [h a (by simp),h b (by simp)]
        | some i => exact h i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_eraseNone.mpr hi)))
    · refine ⟨S.eraseNone,by change _ ≤ gates t+1+1; exact S.card_eraseNone_le.trans (hs.trans (Nat.le_succ _)),?_⟩
      intro u v h; apply dep; intro i hi; cases i with
      | none => contradiction
      | some i => exact h _ (Finset.mem_eraseNone.mpr hi)

/-- Append the gate for one earlier candidate; false labels use NOT and AND, true labels OR. -/
private def attach {A : Type} (t : Net A) (a : A) (label : Bool) : Net A :=
  match t with
  | .out r => if label then .bin Bool.or a r (.out none) else .neg a (.bin Bool.and none (some r) (.out none))
  | .lit b u => .lit b (attach u (some a) label)
  | .neg i u => .neg i (attach u (some a) label)
  | .bin f i j u => .bin f i j (attach u (some a) label)

private theorem attach_spec {A : Type} (t : Net A) (a : A) (l : Bool) (v : A → Bool) :
    gates (attach t a l) = gates t+1 ∧ value (attach t a l) v = (if v a then l else value t v) := by
  induction t with
  | out r => cases l <;> cases h : v a <;> simp [attach,gates,value,h]
  | lit b u ih => exact ih (some a) (fun o => o.elim b v)
  | neg i u ih => exact ih (some a) (fun o => o.elim (!v i) v)
  | bin f i j u ih =>
    obtain ⟨size,val⟩ := ih (some a) (fun o => o.elim (f (v i) (v j)) v)
    exact ⟨congrArg Nat.succ size,val⟩

private def build {A : Type} : (xs : List Bool) → Bool → (Fin (xs.length+1) → A) → Net A
  | [], d, w => if d then .neg (w 0) (.out none) else .out (w 0)
  | b::xs, d, w => attach (build xs d (fun i => w i.succ)) (w 0) b

private theorem build_spec {A : Type} (xs : List Bool) (d : Bool) (w : Fin (xs.length+1) → A) (v : A → Bool) :
    gates (build xs d w) = xs.length ∧ value (build xs d w) v = select xs d (fun i => v (w i)) := by
  induction xs with
  | nil => cases d <;> cases h : v (w 0) <;> simp [build,gates,value,select,h]
  | cons b xs ih =>
    obtain ⟨h1,h2⟩ := ih (fun i => w i.succ)
    obtain ⟨j1,j2⟩ := attach_spec (build xs d (fun i => w i.succ)) (w 0) b v
    exact ⟨j1.trans (congrArg Nat.succ h1),by simpa only [build,select,h2] using j2⟩

private theorem onto (xs : List Bool) (d u : Bool) : ∃ v, select xs d v = u := by
  induction xs with
  | nil => refine ⟨fun _ => decide (u ≠ d),?_⟩; cases d <;> cases u <;> rfl
  | cons b xs ih => obtain ⟨v,h⟩ := ih; exact ⟨Fin.cons false v,by simpa [select] using h⟩

private theorem essential (xs : List Bool) (d : Bool) (i : Fin (xs.length+1)) :
    ∃ u v, (∀ j, j ≠ i → u j=v j) ∧ select xs d u ≠ select xs d v := by
  induction xs with
  | nil =>
    refine ⟨fun _ => false,fun _ => true,?_,?_⟩
    · intro j hj; apply False.elim; apply hj; apply Fin.ext
      have h₁ : i.val < 1 := i.isLt; have h₂ : j.val < 1 := j.isLt; omega
    · cases d <;> decide
  | cons b xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨w,hw⟩ := onto xs d (!b)
      refine ⟨Fin.cons false w,Fin.cons true w,?_,?_⟩
      · intro j; refine Fin.cases (by simp) (fun _ _ => rfl) j
      · simp [select,hw]
    · obtain ⟨u,v,agree,ne⟩ := ih j
      refine ⟨Fin.cons false u,Fin.cons false v,?_,?_⟩
      · intro a; refine Fin.cases (fun _ => rfl) (fun z hn => ?_) a
        exact agree z (fun eq => hn (congrArg Fin.succ eq))
      · simpa [select] using ne

theorem solution {A : Type} (xs : List Bool) (d : Bool) (w : Fin (xs.length+1) ↪ A) :
    IsLeast {n : Nat | ∃ t : FirstHitGateCount.Net A, FirstHitGateCount.gates t = n ∧
      ∀ v : A → Bool, FirstHitGateCount.value t v = FirstHitGateCount.select xs d (fun i => v (w i))} xs.length := by
  classical
  constructor
  · exact ⟨build xs d w,(build_spec xs d w (fun _ => false)).1,fun v => (build_spec xs d w v).2⟩
  · rintro n ⟨t,rfl,h⟩
    obtain ⟨S,size,dep⟩ := dependency t
    let g := Function.invFun w
    have undo : Function.LeftInverse g w := Function.leftInverse_invFun w.injective
    have covers : ∀ i : Fin (xs.length+1), i ∈ S.image g := by
      intro i; by_contra hi
      obtain ⟨u,v,agree,diff⟩ := essential xs d i
      have eh := dep (fun a => u (g a)) (fun a => v (g a)) (fun a ha => agree (g a) (fun eq => hi (eq ▸ Finset.mem_image_of_mem g ha)))
      have retract (j : Fin (xs.length+1)) : g (w j) = j := undo j
      rw [h,h] at eh; exact diff (by simpa only [retract] using eh)
    have full : S.image g = Finset.univ := Finset.eq_univ_of_forall covers
    have cs := Finset.card_image_le (s:=S) (f:=g); rw [full] at cs; simp only [Finset.card_univ,Fintype.card_fin] at cs; omega
