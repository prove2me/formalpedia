-- Prove2me | solution 1 for OptDQI.lemma_IV_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:16:50.406735+00:00
-- url     : https://prove2.me/submissions/722cb937-e839-4561-a5e3-c0efcf26d290

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

open OptDQI

namespace IV2Aux

/-- The quadratic form $Q(w) = \langle w_L, w_R\rangle$, so that $S_k = \{Q = 1\}$, $R_k = \{Q = 0\}$. -/
def Q {k : ℕ} (w : V k) : ZMod 2 := ip w.1 w.2

lemma ip_add_left {k : ℕ} (x x' y : Fin k → ZMod 2) : ip (x + x') y = ip x y + ip x' y := by
  simp [ip, add_mul, Finset.sum_add_distrib]

lemma ip_add_right {k : ℕ} (x y y' : Fin k → ZMod 2) : ip x (y + y') = ip x y + ip x y' := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma ip_sub_left {k : ℕ} (x x' y : Fin k → ZMod 2) : ip (x - x') y = ip x y - ip x' y := by
  simp [ip, sub_mul, Finset.sum_sub_distrib]

lemma ip_sub_right {k : ℕ} (x y y' : Fin k → ZMod 2) : ip x (y - y') = ip x y - ip x y' := by
  simp [ip, mul_sub, Finset.sum_sub_distrib]

/-- Expansion $Q(a + u) = Q(a) + \langle a_L, u_R\rangle + \langle u_L, a_R\rangle + Q(u)$. -/
lemma Q_add {k : ℕ} (a u : V k) :
    Q (a + u) = Q a + ip a.1 u.2 + ip u.1 a.2 + Q u := by
  simp only [Q, Prod.fst_add, Prod.snd_add, ip_add_left, ip_add_right]
  ring

/-- The level set `{v | v - a ∈ W ∧ g (v - a) = c}` of a function `g` satisfying the affine identity
`g (x - y + z) = g x - g y + g z` is an affine subspace (possibly empty). -/
def levelSet {k : ℕ} (a : V k) (W : Submodule (ZMod 2) (V k)) (g : V k → ZMod 2)
    (hg : ∀ x y z, g (x - y + z) = g x - g y + g z) (c : ZMod 2) :
    AffineSubspace (ZMod 2) (V k) where
  carrier := {v | v - a ∈ W ∧ g (v - a) = c}
  smul_vsub_vadd_mem' t p₁ p₂ p₃ h₁ h₂ h₃ := by
    have ht : t = 0 ∨ t = 1 := by revert t; decide
    rcases ht with rfl | rfl
    · simpa using h₃
    · simp only [one_smul, vsub_eq_sub, vadd_eq_add, Set.mem_setOf_eq]
      have he : p₁ - p₂ + p₃ - a = (p₁ - a) - (p₂ - a) + (p₃ - a) := by abel
      rw [he]
      refine ⟨W.add_mem (W.sub_mem h₁.1 h₂.1) h₃.1, ?_⟩
      rw [hg, h₁.2, h₂.2, h₃.2]
      ring

lemma coe_levelSet {k : ℕ} (a : V k) (W : Submodule (ZMod 2) (V k)) (g : V k → ZMod 2)
    (hg : ∀ x y z, g (x - y + z) = g x - g y + g z) (c : ZMod 2) :
    (levelSet a W g hg c : Set (V k)) = {v | v - a ∈ W ∧ g (v - a) = c} := rfl

/-- Translation does not change cardinalities. -/
lemma ncard_shift {k : ℕ} (a : V k) (P : V k → Prop) :
    {v : V k | P (v - a)}.ncard = {x : V k | P x}.ncard := by
  have h : {v : V k | P (v - a)} = (fun x => x + a) '' {x | P x} := by
    ext v
    constructor
    · intro hv; exact ⟨v - a, hv, sub_add_cancel v a⟩
    · rintro ⟨x, hx, rfl⟩
      show P (x + a - a)
      rwa [add_sub_cancel_right]
  rw [h, Set.ncard_image_of_injective _ (add_left_injective a)]

lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x | P x}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

end IV2Aux

open IV2Aux in
theorem solution (k : ℕ) (hk : 1 ≤ k) (a₁ a₂ : V k) (W : Submodule (ZMod 2) (V k)) :
    ∃ B₁ B₂ : AffineSubspace (ZMod 2) (V k),
      ((AffineSubspace.mk' a₁ W : Set (V k)) ∩ Rset k).ncard +
          ((AffineSubspace.mk' a₂ W : Set (V k)) ∩ Sset k).ncard =
        (B₁ : Set (V k)).ncard + 2 * ((B₂ : Set (V k)) ∩ Sset k).ncard ∧
      (B₁ : Set (V k)).ncard + (B₂ : Set (V k)).ncard = (W : Set (V k)).ncard := by
  classical
  -- `g x = 1_{S}(a₁ + x) + 1_{S}(a₂ + x)`; its quadratic parts cancel in characteristic two
  set g : V k → ZMod 2 := fun u => Q (a₁ + u) + Q (a₂ + u) with hgdef
  set L : V k → ZMod 2 := fun u => ip a₁.1 u.2 + ip u.1 a₁.2 + ip a₂.1 u.2 + ip u.1 a₂.2 with hLdef
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hgL : ∀ u, g u = (Q a₁ + Q a₂) + L u := by
    intro u
    simp only [hgdef, hLdef, Q_add]
    linear_combination (Q u) * h2
  have hL : ∀ x y z, L (x - y + z) = L x - L y + L z := by
    intro x y z
    simp only [hLdef, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, ip_add_left,
      ip_add_right, ip_sub_left, ip_sub_right]
    ring
  have hg : ∀ x y z, g (x - y + z) = g x - g y + g z := by
    intro x y z
    rw [hgL, hgL x, hgL y, hgL z, hL]
    ring
  refine ⟨levelSet a₁ W g hg 0, levelSet a₂ W g hg 1, ?_⟩
  -- rewrite every count as a count of vectors `x ∈ W`
  have e1 : ((AffineSubspace.mk' a₁ W : Set (V k)) ∩ Rset k).ncard =
      {x | x ∈ W ∧ Q (a₁ + x) = 0}.ncard := by
    rw [← ncard_shift a₁ (fun x => x ∈ W ∧ Q (a₁ + x) = 0)]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Rset,
      Set.mem_setOf_eq, Q, add_sub_cancel]
  have e2 : ((AffineSubspace.mk' a₂ W : Set (V k)) ∩ Sset k).ncard =
      {x | x ∈ W ∧ Q (a₂ + x) = 1}.ncard := by
    rw [← ncard_shift a₂ (fun x => x ∈ W ∧ Q (a₂ + x) = 1)]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Sset,
      Set.mem_setOf_eq, Q, add_sub_cancel]
  have e3 : ((levelSet a₁ W g hg 0 : Set (V k))).ncard = {x | x ∈ W ∧ g x = 0}.ncard := by
    rw [coe_levelSet]
    exact ncard_shift a₁ (fun x => x ∈ W ∧ g x = 0)
  have e4 : ((levelSet a₂ W g hg 1 : Set (V k)) ∩ Sset k).ncard =
      {x | x ∈ W ∧ g x = 1 ∧ Q (a₂ + x) = 1}.ncard := by
    rw [← ncard_shift a₂ (fun x => x ∈ W ∧ g x = 1 ∧ Q (a₂ + x) = 1), coe_levelSet]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Sset, Q, add_sub_cancel, and_assoc]
  have e5 : ((levelSet a₂ W g hg 1 : Set (V k))).ncard = {x | x ∈ W ∧ g x = 1}.ncard := by
    rw [coe_levelSet]
    exact ncard_shift a₂ (fun x => x ∈ W ∧ g x = 1)
  have e6 : (W : Set (V k)).ncard = {x | x ∈ W}.ncard := rfl
  rw [e1, e2, e3, e4, e5, e6]
  simp only [ncard_setOf_eq_card_filter, Finset.card_filter]
  have hcases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  constructor
  · rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [hgdef]
    by_cases hW : x ∈ W
    · rcases hcases (Q (a₁ + x)) with h1 | h1 <;> rcases hcases (Q (a₂ + x)) with h3 | h3 <;>
        simp [hW, h1, h3] <;> decide
    · simp [hW]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hW : x ∈ W
    · rcases hcases (g x) with h1 | h1 <;> simp [hW, h1]
    · simp [hW]
