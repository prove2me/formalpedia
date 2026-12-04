-- Prove2me | solution 1 for TwinWidthI.BallGraph.grid_subgraph_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T09:49:32.508357+00:00
-- url     : https://prove2.me/submissions/b7aeb84c-cb1f-4081-80cb-423fef4edea0

import Definitions.hex_a6.hex_18.Def_TwinWidthI_BallGraph_Setting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Maps

open Finset TwinWidthI.BoolWidth TwinWidthI.BallGraph

namespace GridProof
variable {V : Type*} [Fintype V] [DecidableEq V]
private abbrev Part (V : Type*) [Fintype V] [DecidableEq V] := Finpartition (univ : Finset V)
private def fiber (f : V → ℕ) (a : ℕ) := univ.filter fun x => f x = a
private def partition (f : V → ℕ) : Part V := by
  letI : DecidableRel (Setoid.ker f).r := fun x y => decEq (f x) (f y)
  exact Finpartition.ofSetoid (Setoid.ker f)
private lemma parts (f : V → ℕ) : (partition f).parts = univ.image (fun x => fiber f (f x)) := by
  change (univ.image fun x => univ.filter (fun y => f x = f y)) = _
  simp only [fiber, eq_comm]
omit [DecidableEq V] in
private lemma mem_fiber (f : V → ℕ) (a : ℕ) (v : V) : v ∈ fiber f a ↔ f v = a := by simp [fiber]
private lemma mem_parts (f : V → ℕ) (X : Finset V) :
    X ∈ (partition f).parts ↔ ∃ x, X = fiber f (f x) := by simp [parts, eq_comm]
private lemma injective_bot (f : V → ℕ) (hf : Function.Injective f) : partition f = ⊥ := by
  ext X : 2
  rw [mem_parts, Finpartition.mem_bot_iff]
  have h (x : V) : fiber f (f x) = {x} := by ext y; simp [fiber,hf.eq_iff]
  simp [h, eq_comm]
private lemma same_partition (f g : V → ℕ) (h : ∀ x y, f x = f y ↔ g x = g y) : partition f = partition g := by
  ext X : 2
  simp only [mem_parts]
  have e (x : V) : fiber f (f x) = fiber g (g x) := by ext y; simp [mem_fiber, h]
  simp only [e]

private def Good (H : SimpleGraph V) (t : ℕ) (Q : Part V) : Prop :=
  ∃ (N : ℕ) (P : Fin (N+1) → Part V), P 0 = Q ∧ (P (Fin.last N)).parts.card ≤ 1 ∧
    (∀ i : Fin N, IsMergeStep (P i.castSucc) (P i.succ)) ∧ ∀ i, IsRedDPartition H (P i) t
private lemma good_end {H : SimpleGraph V} {t : ℕ} {P : Part V} (hc : P.parts.card ≤ 1)
    (hd : IsRedDPartition H P t) : Good H t P :=
  ⟨0, fun _ => P, rfl, hc, Fin.elim0, fun _ => hd⟩
private lemma good_step {H : SimpleGraph V} {t : ℕ} {P Q : Part V} (hm : P = Q ∨ IsMergeStep P Q)
    (hd : IsRedDPartition H P t) (hq : Good H t Q) : Good H t P := by
  rcases hm with rfl | hm
  · exact hq
  obtain ⟨N,F,h0,hl,hs,hw⟩ := hq
  refine ⟨N+1, Fin.cons P F, rfl, ?_, ?_, ?_⟩
  · exact hl
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [h0] using hm
    · rw [Fin.castSucc_succ]
      exact hs j
  · exact Fin.cases hd hw

private lemma relabel (f : V → ℕ) (a b : ℕ) (hab : a ≠ b) :
    let g := fun x => if f x = b then a else f x
    partition f = partition g ∨ IsMergeStep (partition f) (partition g) := by
  classical
  dsimp only
  let g := fun x => if f x = b then a else f x
  change partition f = partition g ∨ IsMergeStep (partition f) (partition g)
  by_cases ha : ∃ x, f x = a
  · by_cases hb : ∃ x, f x = b
    · right
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      have ha' := (mem_parts f (fiber f a)).2 ⟨u, by rw [hu]⟩
      have hb' := (mem_parts f (fiber f b)).2 ⟨v, by rw [hv]⟩
      have ne : fiber f a ≠ fiber f b := by
        intro e
        have h := (mem_fiber f a u).2 hu
        rw [e,mem_fiber] at h
        exact hab (hu.symm.trans h)
      have merged : fiber g a = fiber f a ∪ fiber f b := by
        ext x; simp only [mem_fiber, mem_union, g]; split <;> simp_all
      have fixed (c : ℕ) (hc : c ≠ a) (hc' : c ≠ b) : fiber g c = fiber f c := by
        ext x; simp only [mem_fiber, g]; split <;> omega
      refine ⟨_, ha', _, hb', ne, ?_⟩
      ext Z
      simp only [mem_parts,mem_insert,mem_erase]
      constructor
      · rintro ⟨x,rfl⟩
        by_cases hx : f x = b
        · left; simpa [g,hx] using merged
        by_cases hy : f x = a
        · left; simpa [g,hx,hy,hab] using merged
        have gx : g x = f x := if_neg hx
        rw [gx, fixed _ hy hx]
        have hne (c : ℕ) (hc : f x ≠ c) : fiber f (f x) ≠ fiber f c := by
          intro e; have h := (mem_fiber f (f x) x).2 rfl
          rw [e,mem_fiber] at h; exact hc h
        exact Or.inr ⟨hne _ hx,hne _ hy, x,rfl⟩
      · rintro (rfl | ⟨hZb,hZa,x,rfl⟩)
        · exact ⟨u, by simpa [g,hu,hab] using merged.symm⟩
        · have xa : f x ≠ a := fun h => hZa (congrArg (fiber f) h)
          have xb : f x ≠ b := fun h => hZb (congrArg (fiber f) h)
          have gx : g x = f x := if_neg xb
          exact ⟨x, by rw [gx, fixed _ xa xb]⟩
    · left; apply same_partition; intro x y
      have nb (z : V) : f z ≠ b := fun h => hb ⟨z,h⟩
      simp [g,nb]
  · left; apply same_partition; intro x y
    have na (z : V) : f z ≠ a := fun h => ha ⟨z,h⟩
    have nx := na x
    have ny := na y
    dsimp [g]; split <;> split <;> omega


private def mark (k x : ℕ) := if x/2 < k then 2*(x/2) else x
private lemma mark_next (k x : ℕ) : mark (k+1) x = if mark k x = 2*k+1 then 2*k else mark k x := by
  simp only [mark]; split <;> split <;> split <;> omega
private def options (k a s : ℕ) : Finset ℕ := {mark k (a+s),mark k (a+1+s),mark k (a-s)}
private lemma option_mem (k x y s : ℕ) (hs : s = 1 ∨ ∃ e, s = 2*e)
    (hxy : x+s = y ∨ y+s = x) (hne : mark k y ≠ mark k x) :
    mark k y ∈ options k (mark k x) s := by
  let a := mark k x
  change mark k y ∈ options k a s
  have ha : x = a ∨ x = a+1 := by dsimp [a,mark]; split <;> omega
  simp only [options, mem_insert, mem_singleton]
  rcases hxy with h | h
  · rcases ha with ha | ha
    · left; congr 1; omega
    · right; left; congr 1; omega
  · right; right
    rcases ha with ha | ha
    · congr 1; omega
    have small : x/2 < k ∧ a = 2*(x/2) := by
      dsimp [a,mark] at ha ⊢; split at ha <;> split <;> omega
    rcases hs with rfl | ⟨e,rfl⟩
    · have hy : y = a := by omega
      exfalso; apply hne
      change mark k y = a
      simp only [mark]; split <;> omega
    · simp only [mark]; split <;> split <;> omega

private lemma power_step (e : ℕ) : 2^e = 1 ∨ ∃ k : ℕ, 2^e = 2*k := by
  cases e with
  | zero => left; rfl
  | succ e => exact Or.inr ⟨2^e, by rw [pow_succ, Nat.mul_comm]⟩
private def Strides {d : ℕ} (H : SimpleGraph V) (f : V → ℕ) (e : Fin d → ℕ) : Prop :=
  ∀ x y, H.Adj x y → f x = f y ∨ ∃ j, f x + 2^(e j) = f y ∨ f y + 2^(e j) = f x
private lemma width {d : ℕ} (H : SimpleGraph V) (f : V → ℕ) (e : Fin d → ℕ)
    (hf : Strides H f e) (k : ℕ) : IsRedDPartition H (partition (mark k ∘ f)) (3*d) := by
  classical
  let g := mark k ∘ f
  intro X hX
  obtain ⟨u,rfl⟩ := (mem_parts g X).1 hX
  let labels := univ.biUnion (fun j => options k (g u) (2^(e j)))
  apply le_trans (card_le_card (t := labels.image (fiber g)) ?_)
  · refine (card_image_le.trans (card_biUnion_le.trans ?_))
    calc
      ∑ j : Fin d, (options k (g u) (2^(e j))).card ≤ ∑ _ : Fin d, 3 := by
        apply sum_le_sum; intro j _
        exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
      _ = 3*d := by simp [Nat.mul_comm]
  · intro Y hY
    obtain ⟨hY,hne,x,hx,y,hy,hxy⟩ := mem_filter.1 hY
    obtain ⟨v,rfl⟩ := (mem_parts g Y).1 hY
    have hx' := (mem_fiber g _ x).1 hx
    have hy' := (mem_fiber g _ y).1 hy
    have hne' : g y ≠ g x := fun h => hne (congrArg (fiber g) (hy'.symm.trans (h.trans hx')))
    rcases hf x y hxy with h | ⟨j,h⟩
    · exact False.elim (hne' (congrArg (mark k) h.symm))
    · apply mem_image.2 ⟨g y, ?_, congrArg (fiber g) hy'⟩
      apply mem_biUnion.2 ⟨j,mem_univ _, ?_⟩
      rw [← hx']
      exact option_mem _ _ _ _ (power_step _) h hne'

omit [Fintype V] [DecidableEq V] in
private lemma half_stride {d : ℕ} {H : SimpleGraph V} {f : V → ℕ} {e : Fin d → ℕ}
    (hf : Strides H f e) : Strides H (fun x => f x / 2) (fun i => e i - 1) := by
  intro x y hxy
  rcases hf x y hxy with h | ⟨j,h⟩
  · exact Or.inl (congrArg (fun n : ℕ => n / 2) h)
  · simp only
    cases he : e j with
    | zero =>
      rw [he, pow_zero] at h
      by_cases heq : f x/2 = f y/2
      · exact Or.inl heq
      · right; refine ⟨j, ?_⟩; simp [he]; omega
    | succ z =>
      rw [he,pow_succ] at h
      right; refine ⟨j, ?_⟩; simp only [he,Nat.add_one_sub_one]; omega

private lemma finish {d : ℕ} (H : SimpleGraph V) (B : ℕ) (f : V → ℕ) (e : Fin d → ℕ)
    (hB : ∀ x, f x ≤ B) (hf : Strides H f e) : Good H (3*d) (partition f) := by
  induction B using Nat.strong_induction_on generalizing f e with
  | h B ih =>
    have zero : (mark 0 ∘ f) = f := by funext x; simp [mark]
    rw [← zero]
    by_cases h : B = 0
    · apply good_end _ (width H f e hf 0)
      apply le_trans (card_le_card (t := {fiber (mark 0 ∘ f) 0}) ?_) (by simp)
      intro X hX; obtain ⟨x,rfl⟩ := (mem_parts _ _).1 hX
      have hfx := hB x
      simp [zero, mark, show f x = 0 by omega]
    · have smaller := ih (B/2) (by omega) (fun x => f x/2) (fun j => e j - 1)
          (fun x => Nat.div_le_div_right (hB x)) (half_stride hf)
      have last : Good H (3*d) (partition (mark (B+1) ∘ f)) := by
        rw [same_partition _ (fun x => f x/2) ?_]
        · exact smaller
        intro x y; have hx := hB x; have hy := hB y
        simp only [Function.comp_apply,mark]; split <;> split <;> omega
      suffices sweep : ∀ k, k ≤ B+1 → Good H (3*d) (partition (mark k ∘ f)) from sweep 0 (by omega)
      intro k hk
      induction diff : B+1-k generalizing k with
      | zero => have : k = B+1 := by omega
                simpa [this] using last
      | succ s ihs =>
        apply good_step _ (width H f e hf k) (ihs (k+1) (by omega) (by omega))
        have hm := relabel (mark k ∘ f) (2*k) (2*k+1) (by omega)
        simpa only [Function.comp_def,mark_next] using hm

private def code {n : ℕ} : (d : ℕ) → (Fin d → Fin n) → ℕ
  | 0, _ => 0
  | d+1, x => (x 0).val + 2^n * code d (x ∘ Fin.succ)
private lemma code_inj {n : ℕ} (d : ℕ) : Function.Injective (@code n d) := by
  induction d with
  | zero => exact fun _ _ _ => funext (fun i => i.elim0)
  | succ d ih =>
    intro x y h
    simp only [code] at h
    have hx := (x 0).isLt.trans (Nat.lt_two_pow_self (n := n))
    have hy := (y 0).isLt.trans (Nat.lt_two_pow_self (n := n))
    have h0 := congrArg (· % 2^n) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h0
    have ht := Nat.add_left_cancel (h0 ▸ h)
    have ht' := ih (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n) ht)
    exact funext (Fin.cases (Fin.ext h0) (fun j => congrFun ht' j))

private lemma code_edge {n : ℕ} (d : ℕ) (x y : Fin d → Fin n) (h : (grid d n).Adj x y) :
    ∃ j : Fin d, code d x + 2^(n*j.val) = code d y ∨ code d y + 2^(n*j.val) = code d x := by
  change ∑ i, |((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ)| = 1 at h
  induction d with
  | zero => simp at h
  | succ d ih =>
    rw [Fin.sum_univ_succ] at h
    let dist (i : Fin d) := |((x i.succ : ℕ) : ℤ) - ((y i.succ : ℕ) : ℤ)|
    change |((x 0 : ℕ) : ℤ) - ((y 0 : ℕ) : ℤ)| + ∑ i, dist i = 1 at h
    have nn (i : Fin d) : 0 ≤ dist i := abs_nonneg _
    have hn : 0 ≤ ∑ i, dist i := sum_nonneg (fun i _ => nn i)
    by_cases h0 : x 0 = y 0
    · rw [h0,sub_self,abs_zero,zero_add] at h
      obtain ⟨j,hj⟩ := ih (x ∘ Fin.succ) (y ∘ Fin.succ) h
      refine ⟨j.succ, ?_⟩
      simp only [code,Fin.val_succ,Nat.mul_succ,pow_add, h0]
      rcases hj with hj | hj
      · left; rw [← hj, Nat.mul_add, Nat.add_assoc, Nat.mul_comm (2^(n*j.val))]
      · right; rw [← hj, Nat.mul_add, Nat.add_assoc, Nat.mul_comm (2^(n*j.val))]
    · have hne : (x 0).val ≠ (y 0).val := fun e => h0 (Fin.ext e)
      have ha := abs_pos.mpr (show ((x 0 : ℕ) : ℤ) - ((y 0 : ℕ) : ℤ) ≠ 0 by omega)
      have ht : ∑ i, dist i = 0 := by omega
      have heq : x ∘ Fin.succ = y ∘ Fin.succ := by
        funext i
        have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).1 ht i (mem_univ _)
        change |((x i.succ : ℕ) : ℤ) - ((y i.succ : ℕ) : ℤ)| = 0 at hi
        rw [abs_eq_zero] at hi
        apply Fin.ext; dsimp; omega
      refine ⟨0, ?_⟩
      simp only [code,Fin.val_zero,Nat.mul_zero,pow_zero,heq]
      by_cases hn0 : 0 ≤ ((x 0 : ℕ) : ℤ) - ((y 0 : ℕ) : ℤ)
      · rw [abs_of_nonneg hn0] at h; omega
      · rw [abs_of_neg (lt_of_not_ge hn0)] at h; omega

private lemma grid_bound {d n : ℕ} (H : SimpleGraph V) (v : V → Fin d → Fin n)
    (hv : Function.Injective v) (he : ∀ x y, H.Adj x y → (grid d n).Adj (v x) (v y)) :
    RedTwinWidthLE H (3*d) := by
  let f := code d ∘ v
  have hf : Strides H f (fun j : Fin d => n*j.val) :=
    fun x y h => Or.inr (code_edge d (v x) (v y) (he x y h))
  have seq := finish H (univ.sup f) f _ (fun x => le_sup (f := f) (mem_univ x)) hf
  rw [injective_bot f ((code_inj d).comp hv)] at seq
  exact seq

private lemma ordinary_of_red {H : SimpleGraph V} {t : ℕ} (h : RedTwinWidthLE H t) :
    TwinWidthLE H t := by
  classical
  obtain ⟨N,P,h0,hl,hs,hw⟩ := h
  refine ⟨N,P,h0,hl,hs,fun i X hX => (card_le_card ?_).trans (hw i X hX)⟩
  intro Y hY
  obtain ⟨hY,hne,het⟩ := mem_filter.1 hY
  refine mem_filter.2 ⟨hY,hne,?_⟩
  by_contra h
  exact het (Or.inr fun x hx y hy he => h ⟨x,hx,y,hy,he⟩)

end GridProof

theorem solution (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (S : Finset (Fin d → Fin n))
    (H : SimpleGraph S) (hH : H ≤ (grid d n).induce (S : Set (Fin d → Fin n))) :
    TwinWidthI.BoolWidth.TwinWidthLE H (3 * d) := by
  exact GridProof.ordinary_of_red (GridProof.grid_bound H Subtype.val Subtype.val_injective (fun _ _ h => hH h))
