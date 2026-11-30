-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.log_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:40:45.840034+00:00
-- url     : https://prove2.me/submissions/19910eeb-0c72-47bb-be29-f73425bb73f7

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.Indef.Tree
theorem _root_.solution {a y : ℝ} (ha : 0 ≤ a) (hy : 1 ≤ y) : Real.log (a * y) ≤ max (Real.log a) 0 + Real.log y := by
  rcases eq_or_lt_of_le ha with h | h
  · rw [← h, zero_mul, Real.log_zero, max_self, zero_add]
    exact Real.log_nonneg hy
  · rw [Real.log_mul h.ne' (by linarith)]
    have := le_max_left (Real.log a) 0
    linarith
end Formalism.L2.Indef.Tree
