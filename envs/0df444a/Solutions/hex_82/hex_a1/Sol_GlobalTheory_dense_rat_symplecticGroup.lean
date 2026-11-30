-- Prove2me | solution 1 for GlobalTheory.dense_rat_symplecticGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:40:53.517702+00:00
-- url     : https://prove2.me/submissions/3690f215-055b-4fdf-ba60-a9f9380f42c2

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
import Theorems.hex_cc.hex_e6.Thm_GlobalTheory_exists_ratMatrix_iff
import Theorems.hex_31.hex_b6.Thm_GlobalTheory_map_ratCast_inv
import Theorems.hex_73.hex_3b.Thm_GlobalTheory_cayley_mem_symplecticGroup
import Theorems.hex_c7.hex_73.Thm_GlobalTheory_mem_closure_rat_symplectic_of_det
import Theorems.hex_60.hex_25.Thm_GlobalTheory_exists_rat_det_ne_zero_of_symplectic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]
namespace GlobalTheory
theorem _root_.solution :
    Dense {γ : Matrix.symplecticGroup l ℝ |
      ∀ i j, ∃ q : ℚ, (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ) i j = q} := by
  rintro ⟨γ, hγ⟩
  obtain ⟨t, ht⟩ := exists_rat_det_ne_zero_of_symplectic γ hγ
  have hJ : J l ℝ * J l ℝ = -1 := J_squared l ℝ
  set X : Matrix (l ⊕ l) (l ⊕ l) ℝ := -((t : ℝ) • J l ℝ) with hX
  have hXlie : Xᵀ * J l ℝ + J l ℝ * X = 0 := by simp [hX, hJ]
  have hXd : (1 + X).det ≠ 0 := by
    have : (1 + X) * (1 - X) = (1 + (t : ℝ) ^ 2) • 1 := by
      simp only [hX, add_mul, mul_sub, one_mul, mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.smul_mul, Matrix.mul_smul, hJ, add_smul, one_smul, smul_smul, smul_neg, sq]
      abel
    have h2 := congrArg det this
    rw [det_mul, det_smul, det_one, mul_one] at h2
    refine left_ne_zero_of_mul (b := (1 - X).det) ?_
    rw [h2]
    positivity
  have hXu : IsUnit (1 + X).det := isUnit_iff_ne_zero.2 hXd
  let δ : symplecticGroup l ℝ := ⟨_, cayley_mem_symplecticGroup X hXlie hXd⟩
  have hδ : (1 + X) * δ.1 = 1 - X := by
    have c : (1 + X) * (1 - X) = (1 - X) * (1 + X) := by noncomm_ring
    change (1 + X) * ((1 - X) * (1 + X)⁻¹) = _
    rw [← Matrix.mul_assoc, c, Matrix.mul_assoc, mul_nonsing_inv _ hXu, mul_one]
  let γ' : symplecticGroup l ℝ := δ⁻¹ * ⟨γ, hγ⟩
  have hγ' : δ.1 * γ'.1 = γ := by
    have : δ * γ' = ⟨γ, hγ⟩ := by simp [γ']
    exact congrArg Subtype.val this
  have hd : (1 + γ'.1).det ≠ 0 := by
    have : (1 + X) * δ.1 * (1 + γ'.1) = (1 + γ) + (t : ℝ) • (J l ℝ * (1 - γ)) := by
      rw [mul_add, mul_one, Matrix.mul_assoc, hγ', hδ]
      simp only [hX, add_mul, mul_sub, one_mul, mul_one, Matrix.neg_mul, Matrix.smul_mul, smul_sub]
      abel
    rw [← this, det_mul] at ht
    exact right_ne_zero_of_mul ht
  have hcl := mem_closure_rat_symplectic_of_det γ'.1 γ'.2 hd
  rw [closure_subtype]
  change γ ∈ _
  rw [← hγ']
  have hc : Continuous (fun A : Matrix (l ⊕ l) (l ⊕ l) ℝ => δ.1 * A) :=
    continuous_const.mul continuous_id
  refine hc.continuousWithinAt.mem_closure hcl ?_
  rintro A ⟨hA, B, rfl⟩
  refine ⟨⟨_, mul_mem δ.2 hA⟩, (exists_ratMatrix_iff _).2 ?_, rfl⟩
  refine ⟨(1 - -(t • J l ℚ)) * (1 + -(t • J l ℚ))⁻¹ * B, ?_⟩
  have hm : (-(t • J l ℚ)).map (Rat.castHom ℝ) = X := by
    rw [hX, ← map_J l (Rat.castHom ℝ)]
    ext i j; simp
  rw [Matrix.map_mul, Matrix.map_mul, map_ratCast_inv, Matrix.map_sub _ (map_sub _),
    Matrix.map_add _ (map_add _), hm, Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory
