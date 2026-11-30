-- Prove2me | solution 1 for GlobalTheory.RunIn.ScalSize.comb_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:49.169355+00:00
-- url     : https://prove2.me/submissions/095e5df3-e8a2-437f-9777-27868e5de290

import Mathlib
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RamifiedPrimePowersSizeBounds
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLatticeWeightScalarNeZeroAndLogBoundsStatement
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunScalarsNeZeroAndLogBounded
import Theorems.hex_7c.hex_96.Thm_GlobalTheory_T_thetaLatticeWeightScalar_ne_zero_and_log_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.ScalSize
variable {D : D7} {j : ℕ}
namespace GlobalTheory.RunIn.ScalSize
theorem _root_.solution (B : WeightFamilies.Prov D) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p : ℕ) (hp : 0 < p)
    (G wL wF : WeightFamilies.Wt D j) (T : ℕ) : comb B hinj EX p G wL wF T ≠ 0 := by
  unfold comb
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (GlobalTheory.T.thetaLatticeWeightScalar_ne_zero_and_log_bounds D B hinj EX j wL).1)) (GlobalTheory.T.thetaLatticeWeightScalar_ne_zero_and_log_bounds D B hinj EX j wF).1
  exact Nat.cast_ne_zero.2 (pow_ne_zero _ hp.ne')
end GlobalTheory.RunIn.ScalSize
