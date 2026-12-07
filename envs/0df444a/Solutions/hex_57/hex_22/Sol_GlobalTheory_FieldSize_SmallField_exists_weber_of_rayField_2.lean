-- Prove2me | solution 2 for GlobalTheory.FieldSize.SmallField.exists_weber_of_rayField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:04.636267+00:00
-- url     : https://prove2.me/submissions/1905e66c-6005-4583-ae3f-efcf142456d1

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_5b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRichSmall
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeWeberRay
import Definitions.hex_28.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberSetSubsetRayFieldStatement
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsRayIntermediateField
import Theorems.hex_9b.hex_b0.Thm_GlobalTheory_FieldSize_SmallField_exists_isRay_intermediateField
import Theorems.hex_fd.hex_06.Thm_GlobalTheory_FieldSize_SmallField_sz_mono
import Theorems.hex_25.hex_b1.Thm_GlobalTheory_FieldSize_log_sizes_of_isRay_natCast
import Theorems.hex_56.hex_0d.Thm_GlobalTheory_T_weber_set_subset_ray_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.SmallField
namespace GlobalTheory.FieldSize.SmallField
theorem _root_.solution (hR : GlobalTheory.NT.RayField) (K : IntermediateField ℚ ℂ) [NumberField K] [IsTotallyComplex K]
    (h2 : Module.finrank ℚ K = 2) (hd : discr K < -4) (n : ℕ) (hodd : Odd n) (h3 : 3 ≤ n) :
    ∃ W : IntermediateField ℚ ℂ, Sz W (7 + 3 / 2 * Real.log |(discr K : ℝ)| + 3 * Real.log n)
        (7 + 3 / 2 * Real.log |(discr K : ℝ)| + 3 * Real.log n) ∧
      ∀ L : PeriodPair, (∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 K, ((a : K) : ℂ) = z) → weberSet L n ⊆ W := by
  have hd1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have : ((discr K : ℤ) : ℝ) < -4 := by exact_mod_cast hd
    rw [abs_of_neg (by linarith)]; linarith
  have hd0 := Real.log_nonneg hd1
  have hn0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hn : 0 < n := by omega
  have hq : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn.ne'
  obtain ⟨R, i1, i2, hRay⟩ := exists_isRay_intermediateField hR K _ hq
  have h := log_sizes_of_isRay_natCast K R h2 n hn hRay
  have hs : Sz (R.restrictScalars ℚ) _ _ := ⟨i1.to_finiteDimensional, h⟩
  refine ⟨R.restrictScalars ℚ, sz_mono hs ?_ ?_, fun L hL => GlobalTheory.T.weber_set_subset_ray_field K h2 hd L hL n hodd h3 R hRay⟩
  · rw [Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    linarith
  · rw [Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
end GlobalTheory.FieldSize.SmallField
