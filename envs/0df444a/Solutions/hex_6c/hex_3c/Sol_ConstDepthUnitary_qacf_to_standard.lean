-- Prove2me | solution 1 for ConstDepthUnitary.qacf_to_standard
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T20:53:20.494164+00:00
-- url     : https://prove2.me/submissions/aaeb5c57-63bc-4d57-949a-81248e167305

import Mathlib
import Definitions.hex_4a.hex_07.Def_ConstDepthUnitary_Circuit

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace ConstDepthUnitary.FanoutAux

open Matrix

variable {W : Type} [Fintype W] [DecidableEq W]

/-- `M` acts only on the wires `S`. -/
def IsLocal (S : Finset W) (M : Matrix (W → Bool) (W → Bool) ℂ) : Prop :=
  ∀ x y x' y' : W → Bool, (∀ v ∈ S, x v = x' v ∧ y v = y' v) → (∀ v ∉ S, x' v = y' v) →
    M x y = if ∀ v ∉ S, x v = y v then M x' y' else 0

theorem IsLocal.zero_of {S : Finset W} {M : Matrix (W → Bool) (W → Bool) ℂ} (hM : IsLocal S M)
    {x y : W → Bool} {v : W} (hv : v ∉ S) (hxy : x v ≠ y v) : M x y = 0 := by
  have := hM x y x (fun u => if u ∈ S then y u else x u) (fun u hu => ⟨rfl, by simp [hu]⟩)
    (fun u hu => by simp [hu])
  rw [this, if_neg]
  exact fun h => hxy (h v hv)

theorem IsLocal.commute {S S' : Finset W} {M N : Matrix (W → Bool) (W → Bool) ℂ}
    (hM : IsLocal S M) (hN : IsLocal S' N) (hd : Disjoint S S') : Commute M N := by
  ext x z
  set y0 : W → Bool := fun v => if v ∈ S then z v else x v
  set y1 : W → Bool := fun v => if v ∈ S' then z v else x v
  have h0 : (M * N) x z = M x y0 * N y0 z := by
    rw [mul_apply, Finset.sum_eq_single y0]
    · intro y _ hy
      by_contra hne
      have ⟨hm, hn⟩ := mul_ne_zero_iff.mp hne
      apply hy
      funext v
      by_cases hv : v ∈ S
      · have hv' : v ∉ S' := Finset.disjoint_left.mp hd hv
        by_contra hyz
        apply hn (hN.zero_of hv' _)
        simp only [y0, hv, if_true] at hyz
        exact hyz
      · by_contra hyz
        apply hm (hM.zero_of hv _)
        simp only [y0, hv, if_false] at hyz
        exact fun h => hyz h.symm
    · simp
  have h1 : (N * M) x z = N x y1 * M y1 z := by
    rw [mul_apply, Finset.sum_eq_single y1]
    · intro y _ hy
      by_contra hne
      have ⟨hn, hm⟩ := mul_ne_zero_iff.mp hne
      apply hy
      funext v
      by_cases hv : v ∈ S'
      · have hv' : v ∉ S := fun h => Finset.disjoint_left.mp hd h hv
        by_contra hyz
        apply hm (hM.zero_of hv' _)
        simp only [y1, hv, if_true] at hyz
        exact hyz
      · by_contra hyz
        apply hn (hN.zero_of hv _)
        simp only [y1, hv, if_false] at hyz
        exact fun h => hyz h.symm
    · simp
  rw [h0, h1]
  by_cases hxz : ∀ v, v ∉ S → v ∉ S' → x v = z v
  · have e1 : M x y0 = M y1 z := by
      rw [hM x y0 y1 z (fun v hv => ⟨?_, ?_⟩) (fun v hv => ?_), if_pos]
      · intro v hv; simp [y0, hv]
      · have : v ∉ S' := Finset.disjoint_left.mp hd hv
        simp [y1, this]
      · simp [y0, hv]
      · by_cases hv' : v ∈ S'
        · simp [y1, hv']
        · simp [y1, hv', hxz v hv hv']
    have e2 : N x y1 = N y0 z := by
      rw [hN x y1 y0 z (fun v hv => ⟨?_, ?_⟩) (fun v hv => ?_), if_pos]
      · intro v hv; simp [y1, hv]
      · have : v ∉ S := fun h => Finset.disjoint_left.mp hd h hv
        simp [y0, this]
      · simp [y1, hv]
      · by_cases hv' : v ∈ S
        · simp [y0, hv']
        · simp [y0, hv', hxz v hv' hv]
    rw [e1, e2, mul_comm]
  · push_neg at hxz
    obtain ⟨v, hvS, hvS', hne⟩ := hxz
    have a1 : N y0 z = 0 := hN.zero_of hvS' (by simp [y0, hvS, hne])
    have a2 : M y1 z = 0 := hM.zero_of hvS (by simp [y1, hvS', hne])
    rw [a1, a2, mul_zero, mul_zero]

theorem gate_isLocal (g : Gate W) : IsLocal g.support g.matrix := by
  intro x y x' y' hS hout
  cases g with
  | one q u =>
    simp only [Gate.support, Finset.mem_singleton] at hS hout ⊢
    simp only [Gate.matrix, of_apply]
    have hq := hS q rfl
    rw [hq.1, hq.2]
    by_cases h : ∀ v, v ≠ q → x v = y v
    · rw [if_pos h, if_pos h, if_pos hout]
    · rw [if_neg h, if_neg h]
  | two p q hpq u =>
    simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hS hout ⊢
    simp only [Gate.matrix, of_apply]
    have hp := hS p (Or.inl rfl)
    have hq := hS q (Or.inr rfl)
    rw [hp.1, hp.2, hq.1, hq.2]
    have e : ∀ x y : W → Bool, ((∀ v, v ≠ p → v ≠ q → x v = y v) ↔ ∀ v, ¬(v = p ∨ v = q) → x v = y v) :=
      fun x y => ⟨fun h v hv => h v (fun e => hv (Or.inl e)) (fun e => hv (Or.inr e)),
        fun h v h1 h2 => h v (by tauto)⟩
    by_cases h : ∀ v, ¬(v = p ∨ v = q) → x v = y v
    · rw [if_pos ((e x y).2 h), if_pos h, if_pos ((e x' y').2 hout)]
    · rw [if_neg (fun h' => h ((e x y).1 h')), if_neg h]
  | fanout c T hc hT =>
    simp only [Gate.support] at hS hout
    simp only [Gate.matrix, of_apply]
    have key : ∀ v ∈ insert c T, (x v = Gate.fanoutMap c T y v ↔ x' v = Gate.fanoutMap c T y' v) := by
      intro v hv
      have hc' := hS c (Finset.mem_insert_self _ _)
      simp only [Gate.fanoutMap, (hS v hv).1, (hS v hv).2, hc'.2]
    by_cases h' : ∀ v ∉ (Gate.fanout c T hc hT).support, x v = y v
    · rw [if_pos h']
      have h : ∀ v ∉ insert c T, x v = y v := h'
      have e1 : x = Gate.fanoutMap c T y ↔ ∀ v ∈ insert c T, x v = Gate.fanoutMap c T y v := by
        constructor
        · intro h' v _; rw [h']
        · intro h'; funext v
          by_cases hv : v ∈ insert c T
          · exact h' v hv
          · have : v ∉ T := fun h'' => hv (Finset.mem_insert_of_mem h'')
            simp [Gate.fanoutMap, this, h v hv]
      have e2 : x' = Gate.fanoutMap c T y' ↔ ∀ v ∈ insert c T, x' v = Gate.fanoutMap c T y' v := by
        constructor
        · intro h' v _; rw [h']
        · intro h'; funext v
          by_cases hv : v ∈ insert c T
          · exact h' v hv
          · have : v ∉ T := fun h'' => hv (Finset.mem_insert_of_mem h'')
            simp [Gate.fanoutMap, this, hout v hv]
      by_cases hh : ∀ v ∈ insert c T, x v = Gate.fanoutMap c T y v
      · rw [if_pos (e1.2 hh), if_pos (e2.2 fun v hv => (key v hv).1 (hh v hv))]
      · rw [if_neg (fun h' => hh (e1.1 h')),
          if_neg (fun h' => hh fun v hv => (key v hv).2 (e2.1 h' v hv))]
    · rw [if_neg h']
      have h : ¬ ∀ v ∉ insert c T, x v = y v := h'
      push_neg at h
      obtain ⟨v, hv, hne⟩ := h
      have : v ∉ T := fun h'' => hv (Finset.mem_insert_of_mem h'')
      rw [if_neg]
      intro h'
      apply hne
      rw [h']; simp [Gate.fanoutMap, this]

theorem gate_commute {g h : Gate W} (hd : Disjoint g.support h.support) :
    Commute g.matrix h.matrix :=
  (gate_isLocal g).commute (gate_isLocal h) hd

end ConstDepthUnitary.FanoutAux



namespace ConstDepthUnitary.FanoutAux

open Matrix

variable {W : Type} [Fintype W] [DecidableEq W]

/-! ### Parallel composition of circuits on disjoint wires -/

def SupIn (C : Circuit W) (S : Finset W) : Prop := ∀ l ∈ C, ∀ g ∈ l.gates, g.support ⊆ S

theorem commute_layer_circuit (a : Layer W) (Y : Circuit W) (S S' : Finset W)
    (ha : ∀ g ∈ a.gates, g.support ⊆ S) (hY : SupIn Y S') (hd : Disjoint S S') :
    Commute a.matrix Y.matrix := by
  induction Y with
  | nil => exact Commute.one_right _
  | cons l Y ih =>
    simp only [Circuit.matrix]
    refine Commute.mul_right (ih fun l' hl' => hY l' (List.mem_cons_of_mem _ hl')) ?_
    unfold Layer.matrix
    refine Commute.list_prod_left _ _ fun A hA => Commute.list_prod_right _ _ fun B hB => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hB
    exact gate_commute (Finset.disjoint_of_subset_left (ha g hg)
      (Finset.disjoint_of_subset_right (hY l (List.mem_cons_self) h hh) hd))

/-- Concatenate the gates of two layers (when their supports are disjoint). -/
noncomputable def Layer.append (a b : Layer W) : Layer W := by
  classical
  exact if h : (a.gates ++ b.gates).Pairwise (fun g h => Disjoint g.support h.support) then
    ⟨_, h⟩ else a

theorem Layer.append_gates (a b : Layer W) (S S' : Finset W) (ha : ∀ g ∈ a.gates, g.support ⊆ S)
    (hb : ∀ g ∈ b.gates, g.support ⊆ S') (hd : Disjoint S S') :
    (Layer.append a b).gates = a.gates ++ b.gates := by
  have h : (a.gates ++ b.gates).Pairwise (fun g h => Disjoint g.support h.support) := by
    rw [List.pairwise_append]
    exact ⟨a.disjoint, b.disjoint, fun g hg h hh =>
      Finset.disjoint_of_subset_left (ha g hg) (Finset.disjoint_of_subset_right (hb h hh) hd)⟩
  unfold Layer.append
  rw [dif_pos h]

noncomputable def merge2 : Circuit W → Circuit W → Circuit W
  | [], B => B
  | a :: A, [] => a :: A
  | a :: A, b :: B => Layer.append a b :: merge2 A B

theorem merge2_spec (A B : Circuit W) (S S' : Finset W) (hA : SupIn A S) (hB : SupIn B S')
    (hd : Disjoint S S') :
    (merge2 A B).matrix = A.matrix * B.matrix ∧ SupIn (merge2 A B) (S ∪ S') ∧
      (merge2 A B).length = max A.length B.length ∧
      (A.IsStandard → B.IsStandard → (merge2 A B).IsStandard) := by
  induction A generalizing B with
  | nil =>
    refine ⟨by simp [merge2, Circuit.matrix], fun l hl g hg => (hB l hl g hg).trans
      Finset.subset_union_right, by simp [merge2], fun _ h => h⟩
  | cons a A ih =>
    cases B with
    | nil =>
      refine ⟨by simp [merge2, Circuit.matrix], fun l hl g hg => (hA l hl g hg).trans
        Finset.subset_union_left, by simp [merge2], fun h _ => h⟩
    | cons b B =>
      have hA' : SupIn A S := fun l hl => hA l (List.mem_cons_of_mem _ hl)
      have hB' : SupIn B S' := fun l hl => hB l (List.mem_cons_of_mem _ hl)
      obtain ⟨i1, i2, i3, i4⟩ := ih B hA' hB'
      have ha : ∀ g ∈ a.gates, g.support ⊆ S := hA a List.mem_cons_self
      have hb : ∀ g ∈ b.gates, g.support ⊆ S' := hB b List.mem_cons_self
      have hg := Layer.append_gates a b S S' ha hb hd
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [merge2, Circuit.matrix]
        rw [i1]
        have hm : (Layer.append a b).matrix = a.matrix * b.matrix := by
          unfold Layer.matrix; rw [hg, List.map_append, List.prod_append]
        rw [hm, Matrix.mul_assoc, ← Matrix.mul_assoc (Circuit.matrix B),
          ← (commute_layer_circuit a B S S' ha hB' hd).eq]
        simp only [Matrix.mul_assoc]
      · intro l hl g hgl
        simp only [merge2, List.mem_cons] at hl
        rcases hl with rfl | hl
        · rw [hg, List.mem_append] at hgl
          rcases hgl with h | h
          · exact (ha g h).trans Finset.subset_union_left
          · exact (hb g h).trans Finset.subset_union_right
        · exact i2 l hl g hgl
      · simp [merge2, i3, Nat.succ_max_succ]
      · intro sA sB l hl g hgl
        simp only [merge2, List.mem_cons] at hl
        rcases hl with rfl | hl
        · rw [hg, List.mem_append] at hgl
          rcases hgl with h | h
          · exact sA a List.mem_cons_self g h
          · exact sB b List.mem_cons_self g h
        · exact i4 (fun l hl => sA l (List.mem_cons_of_mem _ hl))
            (fun l hl => sB l (List.mem_cons_of_mem _ hl)) l hl g hgl

theorem Circuit.matrix_append (A B : Circuit W) :
    Circuit.matrix (A ++ B) = B.matrix * A.matrix := by
  induction A with
  | nil => simp [Circuit.matrix]
  | cons l A ih => simp only [List.cons_append, Circuit.matrix, ih, Matrix.mul_assoc]

/-! ### Permutation matrices and CNOT -/

def perm (f : (W → Bool) → (W → Bool)) : Matrix (W → Bool) (W → Bool) ℂ :=
  Matrix.of fun x y => if x = f y then 1 else 0

theorem perm_mul (f g : (W → Bool) → (W → Bool)) : perm f * perm g = perm (f ∘ g) := by
  ext x z
  rw [mul_apply, Finset.sum_eq_single (g z)]
  · simp [perm]
  · intro y _ hy; simp [perm]; intro h; exact absurd h hy
  · simp

theorem perm_id : perm (id : (W → Bool) → (W → Bool)) = 1 := by
  ext x y; simp [perm, one_apply]

def cnotM : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 ∧ x.2 = xor y.2 y.1 then 1 else 0

theorem cnotM_mem : cnotM ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [mul_apply, star_apply, cnotM, of_apply, one_apply, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp

def cnotU : Matrix.unitaryGroup (Bool × Bool) ℂ := ⟨cnotM, cnotM_mem⟩

def cx (p q : W) (y : W → Bool) : W → Bool := Function.update y q (xor (y q) (y p))

def cxf (p q : W) (y : W → Bool) : W → Bool := if p = q then y else cx p q y

theorem gate_cnot_matrix (p q : W) (h : p ≠ q) :
    (Gate.two p q h cnotU).matrix = perm (cx p q) := by
  ext x y
  simp only [Gate.matrix, perm, of_apply, cnotU, cnotM]
  have e : x = cx p q y ↔ (∀ v, v ≠ p → v ≠ q → x v = y v) ∧ (x p = y p ∧ x q = xor (y q) (y p)) := by
    constructor
    · rintro rfl
      refine ⟨fun v hp hq => by simp [cx, Function.update_apply, hq], ?_, ?_⟩
      · simp [cx, Function.update_apply, h]
      · simp [cx]
    · rintro ⟨h1, h2, h3⟩
      funext v
      by_cases hq : v = q
      · subst hq; simp [cx, h3]
      · by_cases hp : v = p
        · subst hp; simp [cx, Function.update_apply, hq, h2]
        · simp [cx, Function.update_apply, hq, h1 v hp hq]
  by_cases hx : x = cx p q y
  · rw [if_pos hx, if_pos (e.1 hx).1]
    simp [(e.1 hx).2.1, (e.1 hx).2.2]
  · rw [if_neg hx]
    by_cases h1 : ∀ v, v ≠ p → v ≠ q → x v = y v
    · rw [if_pos h1, if_neg]
      exact fun h2 => hx (e.2 ⟨h1, h2⟩)
    · rw [if_neg h1]

noncomputable def cxLayer (p q : W) : Layer W :=
  if h : p ≠ q then ⟨[Gate.two p q h cnotU], List.pairwise_singleton _ _⟩ else ⟨[], List.Pairwise.nil⟩

theorem cxLayer_matrix (p q : W) : (cxLayer p q).matrix = perm (cxf p q) := by
  unfold cxLayer cxf
  by_cases h : p = q
  · simp [h, Layer.matrix]
    exact perm_id.symm
  · simp [h, Layer.matrix, gate_cnot_matrix]

theorem cxLayer_sup (p q : W) : ∀ g ∈ (cxLayer p q).gates, g.support ⊆ {p, q} := by
  intro g hg
  unfold cxLayer at hg
  split_ifs at hg with h
  · simp at hg; subst hg; simp [Gate.support]
  · simp at hg

theorem cxLayer_std (p q : W) : ∀ g ∈ (cxLayer p q).gates, g.IsStandard := by
  intro g hg
  unfold cxLayer at hg
  split_ifs at hg with h
  · simp at hg; subst hg; trivial
  · simp at hg

end ConstDepthUnitary.FanoutAux



namespace ConstDepthUnitary.FanoutAux

open Matrix

variable {W : Type} [Fintype W] [DecidableEq W]

/-! ### The CNOT broadcast tree -/

noncomputable def bc (ts : List W) : Circuit W :=
  if h : 2 ≤ ts.length then
    cxLayer (ts[0]'(by omega)) (ts[(ts.length + 1) / 2]'(by omega)) ::
      merge2 (bc (ts.take ((ts.length + 1) / 2))) (bc (ts.drop ((ts.length + 1) / 2)))
  else []
termination_by ts.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

noncomputable def bcInv (ts : List W) : Circuit W :=
  if h : 2 ≤ ts.length then
    merge2 (bcInv (ts.drop ((ts.length + 1) / 2))) (bcInv (ts.take ((ts.length + 1) / 2))) ++
      [cxLayer (ts[0]'(by omega)) (ts[(ts.length + 1) / 2]'(by omega))]
  else []
termination_by ts.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

def Bf (ts : List W) : (W → Bool) → (W → Bool) :=
  if h : 2 ≤ ts.length then
    Bf (ts.take ((ts.length + 1) / 2)) ∘ Bf (ts.drop ((ts.length + 1) / 2)) ∘
      cxf (ts[0]'(by omega)) (ts[(ts.length + 1) / 2]'(by omega))
  else id
termination_by ts.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

def Bi (ts : List W) : (W → Bool) → (W → Bool) :=
  if h : 2 ≤ ts.length then
    cxf (ts[0]'(by omega)) (ts[(ts.length + 1) / 2]'(by omega)) ∘
      Bi (ts.drop ((ts.length + 1) / 2)) ∘ Bi (ts.take ((ts.length + 1) / 2))
  else id
termination_by ts.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- Strong induction on the length of a list. -/
theorem list_strong_ind (P : List W → Prop)
    (H : ∀ ts : List W, (∀ ts' : List W, ts'.length < ts.length → P ts') → P ts) (ts : List W) :
    P ts := by
  suffices ∀ n, ∀ ts : List W, ts.length = n → P ts from this _ ts rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => intro ts hn; exact H ts fun ts' h' => ih _ (hn ▸ h') ts' rfl

theorem split_facts (ts : List W) (h : 2 ≤ ts.length) (hnd : ts.Nodup) :
    (ts.take ((ts.length + 1) / 2)).Nodup ∧ (ts.drop ((ts.length + 1) / 2)).Nodup ∧
      Disjoint (ts.take ((ts.length + 1) / 2)).toFinset (ts.drop ((ts.length + 1) / 2)).toFinset := by
  have e := List.take_append_drop ((ts.length + 1) / 2) ts
  rw [← e, List.nodup_append] at hnd
  obtain ⟨h1, h2, h3⟩ := hnd
  refine ⟨h1, h2, Finset.disjoint_left.mpr fun v hv hv' => ?_⟩
  rw [List.mem_toFinset] at hv hv'
  exact h3 v hv v hv' rfl

theorem toFinset_split (ts : List W) (k : ℕ) :
    (ts.take k).toFinset ∪ (ts.drop k).toFinset = ts.toFinset := by
  conv_rhs => rw [← List.take_append_drop k ts]
  rw [List.toFinset_append]

theorem bc_spec (ts : List W) (hnd : ts.Nodup) :
    SupIn (bc ts) ts.toFinset ∧ (bc ts).matrix = perm (Bf ts) ∧ (bc ts).IsStandard ∧
      (bc ts).length ≤ Nat.clog 2 ts.length := by
  induction ts using list_strong_ind with
  | H ts ih =>
  by_cases h : 2 ≤ ts.length
  · obtain ⟨n1, n2, hd⟩ := split_facts ts h hnd
    have la : (ts.take ((ts.length + 1) / 2)).length < ts.length := by simp; omega
    have lb : (ts.drop ((ts.length + 1) / 2)).length < ts.length := by simp; omega
    obtain ⟨a1, a2, a3, a4⟩ := ih _ la n1
    obtain ⟨b1, b2, b3, b4⟩ := ih _ lb n2
    obtain ⟨m1, m2, m3, m4⟩ := merge2_spec _ _ _ _ a1 b1 hd
    rw [bc, dif_pos h, Bf, dif_pos h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl g hg
      rcases List.mem_cons.mp hl with rfl | hl
      · refine (cxLayer_sup _ _ g hg).trans ?_
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [List.mem_toFinset]
        rcases hv with rfl | rfl <;> exact List.getElem_mem _
      · rw [← toFinset_split ts ((ts.length + 1) / 2)]
        exact m2 l hl g hg
    · simp only [Circuit.matrix]
      rw [m1, a2, b2, cxLayer_matrix, perm_mul, perm_mul]
      rfl
    · intro l hl g hg
      rcases List.mem_cons.mp hl with rfl | hl
      · exact cxLayer_std _ _ g hg
      · exact m4 a3 b3 l hl g hg
    · simp only [List.length_cons, m3]
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      have hk : (ts.length + 2 - 1) / 2 = (ts.length + 1) / 2 := by omega
      rw [hk]
      have e1 : Nat.clog 2 (ts.take ((ts.length + 1) / 2)).length ≤ Nat.clog 2 ((ts.length + 1) / 2) :=
        Nat.clog_mono_right _ (by simp)
      have e2 : Nat.clog 2 (ts.drop ((ts.length + 1) / 2)).length ≤ Nat.clog 2 ((ts.length + 1) / 2) :=
        Nat.clog_mono_right _ (by simp; omega)
      omega
  · rw [bc, dif_neg h, Bf, dif_neg h]
    refine ⟨fun l hl => by simp at hl, by simp [Circuit.matrix, perm_id], fun l hl => by simp at hl,
      by simp⟩

theorem bcInv_spec (ts : List W) (hnd : ts.Nodup) :
    SupIn (bcInv ts) ts.toFinset ∧ (bcInv ts).matrix = perm (Bi ts) ∧ (bcInv ts).IsStandard ∧
      (bcInv ts).length ≤ Nat.clog 2 ts.length := by
  induction ts using list_strong_ind with
  | H ts ih =>
  by_cases h : 2 ≤ ts.length
  · obtain ⟨n1, n2, hd⟩ := split_facts ts h hnd
    have la : (ts.take ((ts.length + 1) / 2)).length < ts.length := by simp; omega
    have lb : (ts.drop ((ts.length + 1) / 2)).length < ts.length := by simp; omega
    obtain ⟨a1, a2, a3, a4⟩ := ih _ la n1
    obtain ⟨b1, b2, b3, b4⟩ := ih _ lb n2
    obtain ⟨m1, m2, m3, m4⟩ := merge2_spec _ _ _ _ b1 a1 hd.symm
    rw [bcInv, dif_pos h, Bi, dif_pos h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl g hg
      rcases List.mem_append.mp hl with hl | hl
      · rw [← toFinset_split ts ((ts.length + 1) / 2), Finset.union_comm]
        exact m2 l hl g hg
      · rw [List.mem_singleton] at hl
        subst hl
        refine (cxLayer_sup _ _ g hg).trans ?_
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [List.mem_toFinset]
        rcases hv with rfl | rfl <;> exact List.getElem_mem _
    · rw [Circuit.matrix_append, m1, b2, a2]
      simp only [Circuit.matrix, Matrix.one_mul]
      rw [cxLayer_matrix, perm_mul, perm_mul]
    · intro l hl g hg
      rcases List.mem_append.mp hl with hl | hl
      · exact m4 b3 a3 l hl g hg
      · rw [List.mem_singleton] at hl
        subst hl
        exact cxLayer_std _ _ g hg
    · simp only [List.length_append, List.length_singleton, m3]
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      have hk : (ts.length + 2 - 1) / 2 = (ts.length + 1) / 2 := by omega
      rw [hk]
      have e1 : Nat.clog 2 (ts.take ((ts.length + 1) / 2)).length ≤ Nat.clog 2 ((ts.length + 1) / 2) :=
        Nat.clog_mono_right _ (by simp)
      have e2 : Nat.clog 2 (ts.drop ((ts.length + 1) / 2)).length ≤ Nat.clog 2 ((ts.length + 1) / 2) :=
        Nat.clog_mono_right _ (by simp; omega)
      omega
  · rw [bcInv, dif_neg h, Bi, dif_neg h]
    refine ⟨fun l hl => by simp at hl, by simp [Circuit.matrix, perm_id], fun l hl => by simp at hl,
      by simp⟩

/-! ### Linear algebra over `𝔽₂` of the tree maps -/

def xorF (u w : W → Bool) : W → Bool := fun v => xor (u v) (w v)

theorem xor4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem cxf_cxf (p q : W) (y : W → Bool) : cxf p q (cxf p q y) = y := by
  unfold cxf
  by_cases h : p = q
  · simp [h]
  · simp only [h, if_false]
    funext v
    by_cases hv : v = q
    · subst hv; simp [cx, Function.update_apply, h]
    · simp [cx, Function.update_apply, hv]

theorem cxf_add (p q : W) (u w : W → Bool) : cxf p q (xorF u w) = xorF (cxf p q u) (cxf p q w) := by
  unfold cxf
  by_cases h : p = q
  · simp [h]
  · simp only [h, if_false]
    funext v
    by_cases hv : v = q
    · subst hv
      simp only [cx, xorF, Function.update_self, Function.update_of_ne h]
      generalize u v = a; generalize w v = b; generalize u p = c; generalize w p = d
      revert a b c d; decide
    · simp [cx, xorF, Function.update_apply, hv]

theorem cxf_out (p q : W) (y : W → Bool) (v : W) (hv : v ≠ q) : cxf p q y v = y v := by
  unfold cxf; split_ifs
  · rfl
  · simp [cx, Function.update_apply, hv]

theorem cxf_zero (p q : W) (z : W → Bool) (hz : z p = false) : cxf p q z = z := by
  unfold cxf; split_ifs
  · rfl
  · funext v; by_cases hv : v = q
    · subst hv; simp [cx, hz]
    · simp [cx, Function.update_apply, hv]

theorem Bf_Bi (ts : List W) (y : W → Bool) : Bf ts (Bi ts y) = y := by
  induction ts using list_strong_ind generalizing y with
  | H ts ih =>
  by_cases h : 2 ≤ ts.length
  · rw [Bf, dif_pos h, Bi, dif_pos h]
    simp only [Function.comp_apply, cxf_cxf]
    rw [ih _ (by simp; omega), ih _ (by simp; omega)]
  · rw [Bf, dif_neg h, Bi, dif_neg h]; rfl

theorem Bi_out (ts : List W) (y : W → Bool) (v : W) (hv : v ∉ ts) : Bi ts y v = y v := by
  induction ts using list_strong_ind generalizing y with
  | H ts ih =>
  by_cases h : 2 ≤ ts.length
  · rw [Bi, dif_pos h]
    simp only [Function.comp_apply]
    rw [cxf_out _ _ _ _ (fun e => hv (by rw [e]; exact List.getElem_mem _)),
      ih _ (by simp; omega) _ (fun e => hv (List.mem_of_mem_drop e)),
      ih _ (by simp; omega) _ (fun e => hv (List.mem_of_mem_take e))]
  · rw [Bi, dif_neg h]; rfl

theorem Bf_add (ts : List W) (u w : W → Bool) : Bf ts (xorF u w) = xorF (Bf ts u) (Bf ts w) := by
  induction ts using list_strong_ind generalizing u w with
  | H ts ih =>
  by_cases h : 2 ≤ ts.length
  · rw [Bf, dif_pos h]
    simp only [Function.comp_apply]
    rw [cxf_add, ih _ (by simp; omega), ih _ (by simp; omega)]
  · rw [Bf, dif_neg h]; rfl

theorem Bf_zero (ts : List W) (z : W → Bool) (hz : ∀ v ∈ ts, z v = false) : Bf ts z = z := by
  induction ts using list_strong_ind generalizing z with
  | H ts ih =>
  by_cases h : 2 ≤ ts.length
  · rw [Bf, dif_pos h]
    simp only [Function.comp_apply]
    rw [cxf_zero _ _ _ (hz _ (List.getElem_mem _)),
      ih _ (by simp; omega) _ (fun v hv => hz v (List.mem_of_mem_drop hv)),
      ih _ (by simp; omega) _ (fun v hv => hz v (List.mem_of_mem_take hv))]
  · rw [Bf, dif_neg h]; rfl

theorem Bf_single (ts : List W) (hnd : ts.Nodup) (h0 : 0 < ts.length) :
    Bf ts (fun v => decide (v = ts[0])) = fun v => decide (v ∈ ts) := by
  induction ts using list_strong_ind with
  | H ts ih =>
  by_cases h : 2 ≤ ts.length
  · obtain ⟨n1, n2, hd⟩ := split_facts ts h hnd
    rw [Bf, dif_pos h]
    simp only [Function.comp_apply]
    set k := (ts.length + 1) / 2 with hk
    have hk1 : 0 < k := by omega
    have hk2 : k < ts.length := by omega
    have hne : ts[0] ≠ ts[k] := by
      intro e
      have := (List.Nodup.getElem_inj_iff hnd).mp e
      omega
    have la : (ts.take k).length < ts.length := by simp; omega
    have lb : (ts.drop k).length < ts.length := by simp; omega
    have ha0 : 0 < (ts.take k).length := by simp; omega
    have hb0 : 0 < (ts.drop k).length := by simp; omega
    have IA := ih _ la n1 ha0
    have IB := ih _ lb n2 hb0
    have ea : (ts.take k)[0] = ts[0] := by simp
    have eb : (ts.drop k)[0] = ts[k] := by simp
    rw [ea] at IA
    rw [eb] at IB
    have c1 : cxf ts[0] ts[k] (fun v => decide (v = ts[0])) =
        xorF (fun v => decide (v = ts[0])) (fun v => decide (v = ts[k])) := by
      unfold cxf; rw [if_neg hne]
      funext v
      by_cases hv : v = ts[k]
      · subst hv; simp [cx, xorF, Ne.symm hne]
      · simp [cx, xorF, Function.update_apply, hv]
    have t0b : ts[0] ∉ ts.drop k := by
      intro hm
      have hm' : ts[0] ∈ ts.take k := List.mem_iff_getElem.mpr ⟨0, ha0, ea⟩
      exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hm') (List.mem_toFinset.mpr hm)
    rw [c1, Bf_add, IB, Bf_zero (ts.drop k) (fun v => decide (v = ts[0])) (fun v hv => by
      simp only [decide_eq_false_iff_not]; rintro rfl; exact t0b hv), Bf_add, IA,
      Bf_zero _ (fun v => decide (v ∈ ts.drop k)) (fun v hv => by
        simp only [decide_eq_false_iff_not]; intro hv'
        exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hv'))]
    funext v
    simp only [xorF]
    have hv : v ∈ ts ↔ v ∈ ts.take k ∨ v ∈ ts.drop k := by
      conv_lhs => rw [← List.take_append_drop k ts]
      exact List.mem_append
    by_cases h1 : v ∈ ts.take k
    · have h2 : v ∉ ts.drop k := fun h2 =>
        Finset.disjoint_left.mp hd (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
      simp [h1, h2, hv.2 (Or.inl h1)]
    · by_cases h2 : v ∈ ts.drop k
      · simp [h1, h2, hv.2 (Or.inr h2)]
      · have : v ∉ ts := fun h3 => (hv.1 h3).elim h1 h2
        simp [h1, h2, this]
  · rw [Bf, dif_neg h]
    have h1 : ts.length = 1 := by omega
    obtain ⟨t, rfl⟩ : ∃ t, ts = [t] := List.length_eq_one_iff.mp h1
    funext v
    simp

/-- The fan-out identity: `fanout(c → ts) = B ∘ CNOT(c → ts[0]) ∘ B⁻¹`. -/
theorem fanout_identity (ts : List W) (hnd : ts.Nodup) (h0 : 0 < ts.length) (c : W) (hc : c ∉ ts)
    (y : W → Bool) :
    Bf ts (cxf c ts[0] (Bi ts y)) = fun v => if v ∈ ts then xor (y v) (y c) else y v := by
  have hct : c ≠ ts[0] := fun e => hc (e ▸ List.getElem_mem _)
  have e1 : cxf c ts[0] (Bi ts y) = xorF (Bi ts y) (fun v => y c && decide (v = ts[0])) := by
    unfold cxf; rw [if_neg hct]
    funext v
    by_cases hv : v = ts[0]
    · subst hv; simp [cx, xorF, Bi_out ts y c hc]
    · simp [cx, xorF, Function.update_apply, hv]
  rw [e1, Bf_add, Bf_Bi]
  have e2 : Bf ts (fun v => y c && decide (v = ts[0])) = fun v => y c && decide (v ∈ ts) := by
    cases hy : y c
    · simp only [Bool.false_and]
      exact Bf_zero ts _ (fun _ _ => rfl)
    · simp only [Bool.true_and]
      exact Bf_single ts hnd h0
  rw [e2]
  funext v
  by_cases hv : v ∈ ts <;> simp [xorF, hv]

end ConstDepthUnitary.FanoutAux



namespace ConstDepthUnitary.FanoutAux

open Matrix

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Compile one gate into one- and two-qubit gates on its own wires. -/
noncomputable def gcomp : Gate W → Circuit W
  | .one q u => [⟨[.one q u], List.pairwise_singleton _ _⟩]
  | .two p q h u => [⟨[.two p q h u], List.pairwise_singleton _ _⟩]
  | .fanout c T _ _ =>
    if h : 0 < T.toList.length then
      bcInv T.toList ++ [cxLayer c (T.toList[0]'h)] ++ bc T.toList
    else []

theorem one_le_clog_card (w : W) : 1 ≤ Nat.clog 2 (Fintype.card W + 1) := by
  have : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w⟩
  exact Nat.clog_pos (by norm_num) (by omega)

theorem single_spec (g : Gate W) :
    let C : Circuit W := [⟨[g], List.pairwise_singleton _ _⟩]
    SupIn C g.support ∧ C.matrix = g.matrix ∧ (g.IsStandard → C.IsStandard) ∧ C.length = 1 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro l hl g' hg'
    simp only [List.mem_singleton] at hl
    subst hl
    simp only [List.mem_singleton] at hg'
    subst hg'
    exact le_rfl
  · simp [Circuit.matrix, Layer.matrix]
  · intro hs l hl g' hg'
    simp only [List.mem_singleton] at hl
    subst hl
    simp only [List.mem_singleton] at hg'
    subst hg'
    exact hs

theorem gcomp_spec (g : Gate W) :
    SupIn (gcomp g) g.support ∧ (gcomp g).matrix = g.matrix ∧ (gcomp g).IsStandard ∧
      (gcomp g).length ≤ 3 * Nat.clog 2 (Fintype.card W + 1) := by
  cases g with
  | one q u =>
    obtain ⟨s1, s2, s3, s4⟩ := single_spec (Gate.one q u)
    refine ⟨s1, s2, s3 trivial, ?_⟩
    simp only [gcomp]
    rw [s4]
    have := one_le_clog_card q
    omega
  | two p q h u =>
    obtain ⟨s1, s2, s3, s4⟩ := single_spec (Gate.two p q h u)
    refine ⟨s1, s2, s3 trivial, ?_⟩
    simp only [gcomp]
    rw [s4]
    have := one_le_clog_card p
    omega
  | fanout c T hc hT =>
    have h0 : 0 < T.toList.length := by
      rw [Finset.length_toList]; exact Finset.card_pos.mpr hT
    have hnd := Finset.nodup_toList T
    have hcl : c ∉ T.toList := by rw [Finset.mem_toList]; exact hc
    obtain ⟨a1, a2, a3, a4⟩ := bc_spec T.toList hnd
    obtain ⟨b1, b2, b3, b4⟩ := bcInv_spec T.toList hnd
    simp only [gcomp, dif_pos h0]
    rw [Finset.toList_toFinset] at a1 b1
    have hTs : T ⊆ (Gate.fanout c T hc hT).support := Finset.subset_insert _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl g hg
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact (b1 l hl g hg).trans hTs
        · rw [List.mem_singleton] at hl
          subst hl
          refine (cxLayer_sup _ _ g hg).trans ?_
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · apply hTs
            rw [← Finset.mem_toList]
            exact List.getElem_mem _
      · exact (a1 l hl g hg).trans hTs
    · rw [Circuit.matrix_append, Circuit.matrix_append, a2, b2]
      simp only [Circuit.matrix, Matrix.one_mul]
      rw [cxLayer_matrix, perm_mul, perm_mul]
      have hf : (Bf T.toList ∘ cxf c T.toList[0] ∘ Bi T.toList) = Gate.fanoutMap c T := by
        funext y
        simp only [Function.comp_apply]
        rw [fanout_identity T.toList hnd h0 c hcl y]
        funext v
        simp [Gate.fanoutMap, Finset.mem_toList]
      rw [hf]
      rfl
    · intro l hl g hg
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact b3 l hl g hg
        · rw [List.mem_singleton] at hl
          subst hl
          exact cxLayer_std _ _ g hg
      · exact a3 l hl g hg
    · simp only [List.length_append, List.length_singleton]
      have e1 : Nat.clog 2 T.toList.length ≤ Nat.clog 2 (Fintype.card W + 1) := by
        apply Nat.clog_mono_right
        rw [Finset.length_toList]
        have := Finset.card_le_univ T
        omega
      have := one_le_clog_card c
      omega

def unionSup : List (Gate W) → Finset W
  | [] => ∅
  | g :: gs => g.support ∪ unionSup gs

theorem disjoint_unionSup (g : Gate W) (gs : List (Gate W))
    (h : ∀ g' ∈ gs, Disjoint g.support g'.support) : Disjoint g.support (unionSup gs) := by
  induction gs with
  | nil => simp [unionSup]
  | cons g' gs ih =>
    simp only [unionSup]
    exact Finset.disjoint_union_right.mpr ⟨h g' List.mem_cons_self,
      ih fun g'' hg'' => h g'' (List.mem_cons_of_mem _ hg'')⟩

theorem lcomp_spec (gs : List (Gate W)) (hgs : gs.Pairwise fun g h => Disjoint g.support h.support) :
    SupIn ((gs.map gcomp).foldr merge2 []) (unionSup gs) ∧
      ((gs.map gcomp).foldr merge2 []).matrix = (gs.map Gate.matrix).prod ∧
      ((gs.map gcomp).foldr merge2 []).IsStandard ∧
      ((gs.map gcomp).foldr merge2 []).length ≤ 3 * Nat.clog 2 (Fintype.card W + 1) := by
  induction gs with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.prod_nil]
    exact ⟨fun l hl => by simp at hl, rfl, fun l hl => by simp at hl, by simp⟩
  | cons g gs ih =>
    rw [List.pairwise_cons] at hgs
    obtain ⟨r1, r2, r3, r4⟩ := ih hgs.2
    obtain ⟨g1, g2, g3, g4⟩ := gcomp_spec g
    obtain ⟨m1, m2, m3, m4⟩ := merge2_spec _ _ _ _ g1 r1 (disjoint_unionSup g gs hgs.1)
    simp only [List.map_cons, List.foldr_cons, List.prod_cons]
    refine ⟨m2, by rw [m1, g2, r2], m4 g3 r3, by rw [m3]; omega⟩

end ConstDepthUnitary.FanoutAux

open ConstDepthUnitary ConstDepthUnitary.FanoutAux in
theorem solution :
    ∃ C : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (D : Circuit W),
      ∃ D' : Circuit W, D'.IsStandard ∧ D'.matrix = D.matrix ∧
        D'.depth ≤ C * D.depth * Nat.clog 2 (Fintype.card W + 1) := by
  refine ⟨3, fun W _ _ D => ?_⟩
  refine ⟨D.flatMap fun l => (l.gates.map gcomp).foldr merge2 [], ?_⟩
  induction D with
  | nil => exact ⟨fun l hl => by simp at hl, by simp [Circuit.matrix], by simp [Circuit.depth]⟩
  | cons l D ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨_, l2, l3, l4⟩ := lcomp_spec l.gates l.disjoint
    rw [List.flatMap_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro l' hl' g hg
      rcases List.mem_append.mp hl' with h | h
      · exact l3 l' h g hg
      · exact i1 l' h g hg
    · rw [Circuit.matrix_append, i2, l2]
      rfl
    · simp only [Circuit.depth, List.length_append, List.length_cons] at i3 ⊢
      nlinarith
