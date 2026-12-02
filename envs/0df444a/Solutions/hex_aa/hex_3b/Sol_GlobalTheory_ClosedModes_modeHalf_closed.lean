-- Prove2me | solution 1 for GlobalTheory.ClosedModes.modeHalf_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:16:00.185879+00:00
-- url     : https://prove2.me/submissions/5e1974bb-56d3-4374-8a35-5a600a55a513

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_94.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EventuallyComparable
import Definitions.hex_af.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsomOfGramEq
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddInvFirstMinimumLeOfMajorants
import Definitions.hex_19.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FjNormMulExpLeSupFlow
import Definitions.hex_18.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EqZeroOfLePolyExp
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_e4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLtMulOfLt
import Theorems.hex_29.hex_e2.Thm_GlobalTheory_ClosedModes_exists_lt_mul_of_lt
import Theorems.hex_db.hex_82.Thm_GlobalTheory_ClosedDiscontinuity_propDisc_and_la1GG
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_MajNear_maj_near_orth
import Theorems.hex_e5.hex_bb.Thm_GlobalTheory_MajorantContinuity_majorant_continuity
import Theorems.hex_7f.hex_84.Thm_GlobalTheory_ModeDecay_fj_eq_zero_of_decay
import Theorems.hex_c4.hex_53.Thm_GlobalTheory_NormFactor_nfac_transform
import Theorems.hex_38.hex_a1.Thm_GlobalTheory_fj_norm_mul_exp_le_sup_flow
import Theorems.hex_85.hex_60.Thm_GlobalTheory_maj_lact_rmul
import Theorems.hex_1e.hex_f1.Thm_GlobalTheory_pnorm_le_exp_neg_tt_near_cusp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.ClosedModes
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ClosedModes
theorem _root_.solution : (∀ (r : ℕ) (X : Data E r), ModeHalfStatement X) := by
  intro r X la F ps a hF hps ha hmean ξ hξ ν hν x hx
  obtain ⟨θ, hθ0, hθ1, hνθ⟩ := exists_lt_mul_of_lt ha hν
  exact ModeDecay.fj_eq_zero_of_decay fj_norm_mul_exp_le_sup_flow
    ClosedDiscontinuity.propDisc_and_la1GG.2 r X la F (θ * a) hF
    (pnorm_le_exp_neg_tt_near_cusp
      (MajNear.maj_near_orth MajorantContinuity.majorant_continuity.1) maj_lact_rmul
      NormFactor.nfac_transform r X la F ps a hF hps ha hmean θ (θ * a) hθ0 hθ1 rfl)
    ξ hξ ν hνθ x hx
end GlobalTheory.ClosedModes
