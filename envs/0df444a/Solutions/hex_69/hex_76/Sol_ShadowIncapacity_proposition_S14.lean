-- Prove2me | solution 1 for ShadowIncapacity.proposition_S14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:25:55.805355+00:00
-- url     : https://prove2.me/submissions/6d86af49-07e3-436b-8bc8-66a7872d73d7

import Mathlib
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

namespace S14aux

/-- The isometry `C² → C³`, `|a⟩ ↦ |a⟩` (range `span{|0⟩, |1⟩}`). -/
def W : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i a => if i = a.castSucc then 1 else 0

lemma W_iso : Wᴴ * W = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [W, Matrix.mul_apply, Fin.sum_univ_three]

/-- Entries of the normalized Choi state `ω^Λ = (1/6) Σ|ii⟩⟨jj| + (1/12)(1 − F)`. -/
lemma choi_entry (i k j l : Fin 3) :
    choiStateΛ (i, k) (j, l) =
      (if i = k ∧ j = l then (1 / 6 : ℂ) else 0) + (if i = j ∧ k = l then 1 / 12 else 0) -
        (if i = l ∧ j = k then 1 / 12 else 0) := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp [choiStateΛ, ampR, Λ, maxEnt, Matrix.trace, Fin.sum_univ_three] <;> norm_num

/-- Compression by `W ⊗ W` just restricts the entries to the qubit labels. -/
lemma sigma_entry (a b c d : Fin 2) :
    ((W ⊗ₖ W)ᴴ * choiStateΛ * (W ⊗ₖ W)) (a, b) (c, d) =
      choiStateΛ (a.castSucc, b.castSucc) (c.castSucc, d.castSucc) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, W,
    Matrix.of_apply, Fintype.sum_prod_type, star_mul', RCLike.star_def,
    apply_ite (starRingEnd ℂ), map_one, map_zero]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]

lemma ptB_kron {A B : Type} (α : Op A) (β : Op B) : ptB (α ⊗ₖ β) = α ⊗ₖ βᵀ := by
  ext x y; simp [ptB, Matrix.kroneckerMap_apply]

lemma ptB_sum {A B : Type} {k : ℕ} (M : Fin k → Op (A × B)) :
    ptB (∑ i, M i) = ∑ i, ptB (M i) := by
  ext x y; simp [ptB, Matrix.sum_apply]

/-- PPT criterion: a negative expectation of the partial transpose excludes separability. -/
lemma not_sep_of_witness {A B : Type} [Fintype A] [Fintype B] (σ : Op (A × B))
    (v : A × B → ℂ) (hv : (star v ⬝ᵥ (ptB σ *ᵥ v)).re < 0) : ¬ IsSeparable σ := by
  rintro ⟨k, α, β, hpsd, rfl⟩
  have hpt : (ptB (∑ i, α i ⊗ₖ β i)).PosSemidef := by
    rw [ptB_sum]
    refine posSemidef_sum _ fun i _ => ?_
    rw [ptB_kron]
    exact (hpsd i).1.kronecker (hpsd i).2.transpose
  have := hpt.dotProduct_mulVec_nonneg v
  exact absurd (Complex.nonneg_iff.mp this).1 (not_le.mpr hv)

/-- The singlet direction `|01⟩ − |10⟩`. -/
def vsing : Fin 2 × Fin 2 → ℂ := fun x =>
  if x = (0, 1) then 1 else if x = (1, 0) then -1 else 0

lemma vsing00 : vsing (0, 0) = 0 := by simp [vsing]
lemma vsing01 : vsing (0, 1) = 1 := by simp [vsing]
lemma vsing10 : vsing (1, 0) = -1 := by simp [vsing]
lemma vsing11 : vsing (1, 1) = 0 := by simp [vsing]

end S14aux

open S14aux in
/-- **Proposition S14** (One-copy distillability of the Choi state; arXiv:2607.24693v3,
p. S18). There are local rank-two projections `P_A`, `P_B` such that
`(P_A ⊗ P_B) ω^Λ (P_A ⊗ P_B)` is nonzero and, as a two-qubit state, entangled. -/
theorem solution : OneCopyDistillable choiStateΛ := by
  refine ⟨W, W, W_iso, W_iso, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h (0, 0)) (0, 0)
    rw [sigma_entry, choi_entry] at this
    norm_num at this
  · apply not_sep_of_witness _ vsing
    simp only [dotProduct, Matrix.mulVec, ptB, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, sigma_entry, choi_entry, vsing00, vsing01, vsing10, vsing11]
    norm_num
    simp [vsing]
