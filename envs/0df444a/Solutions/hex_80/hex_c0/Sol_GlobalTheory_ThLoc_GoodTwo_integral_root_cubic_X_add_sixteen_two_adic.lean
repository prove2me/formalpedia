-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.integral_root_cubic_X_add_sixteen_two_adic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:54:32.283986+00:00
-- url     : https://prove2.me/submissions/475f2795-b1dd-4aea-97e2-5437beac07bb

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_66.hex_c8.Thm_GlobalTheory_ThLoc_GoodTwo_cubic_norm_sixteen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution : RootCubic := by
  intro j r hj h
  by_contra hr
  push Not at hr
  have h16 : ‖(16 : ℂ_[2])‖ < ‖r‖ := by rw [cubic_norm_sixteen]; linarith
  have e : ‖r + 16‖ = ‖r‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h16.ne', max_eq_left h16.le]
  have hn : ‖r + 16‖ ^ 3 = ‖j‖ * ‖r‖ := by
    rw [← norm_pow, h, norm_mul]
  rw [e] at hn
  have hpos : 0 < ‖r‖ := by linarith
  have : ‖r‖ ^ 3 ≤ ‖r‖ := by rw [hn]; exact mul_le_of_le_one_left (norm_nonneg _) hj
  have h2 : 1 < ‖r‖ ^ 2 := one_lt_pow₀ hr (by norm_num)
  nlinarith [mul_lt_mul_of_pos_left h2 hpos]
end GlobalTheory.ThLoc.GoodTwo
