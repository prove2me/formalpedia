-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.bddPow_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:02:19.282418+00:00
-- url     : https://prove2.me/submissions/df8f616e-3d0b-4156-b14e-b19a3653d36d

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Theorems.hex_42.hex_b3.Thm_GlobalTheory_JR_UnitChar_pow_one_sub_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution [IsUltrametricDist E] (g : unitaryGroup (Fin r) E) (P : Matrix (Fin r) (Fin r) E) (c s : E)
    (hP : P * P = s • P) (hζ : ‖1 - c * s‖ ≤ 1) (hg : (g : Matrix (Fin r) (Fin r) E) = 1 - c • P) : BddPow g := by
  refine ⟨1 + ‖c‖ * ∑ i, ∑ j, ‖P i j‖, fun n i j => ?_⟩
  obtain ⟨b, hb, hbn⟩ := pow_one_sub_smul P c s hP hζ n
  have hP1 : ‖P i j‖ ≤ ∑ i, ∑ j, ‖P i j‖ :=
    (Finset.single_le_sum (f := fun j => ‖P i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖P i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have h1 : ‖(1 : Matrix (Fin r) (Fin r) E) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [SubmonoidClass.coe_pow, hg, hb, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc ‖(1 : Matrix (Fin r) (Fin r) E) i j - b * P i j‖ ≤ ‖(1 : Matrix (Fin r) (Fin r) E) i j‖ + ‖b * P i j‖ :=
        norm_sub_le _ _
    _ ≤ 1 + ‖c‖ * ∑ i, ∑ j, ‖P i j‖ := by
        rw [norm_mul]
        exact add_le_add h1 ((mul_le_mul_of_nonneg_right hbn (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)))
end GlobalTheory.JR.UnitChar
