-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WirtingerOperators.zop_AZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:38:02.052577+00:00
-- url     : https://prove2.me/submissions/3d5919cb-7815-4770-854e-36d8456f3085

import Definitions.hex_12.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOfSnd
import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
import Theorems.hex_05.hex_4d.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_qminG
import Theorems.hex_1e.hex_d1.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_contDiff_det_of
import Theorems.hex_1d.hex_ad.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_contDiff_cZ
import Theorems.hex_e1.hex_f4.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_cmul
import Theorems.hex_16.hex_c6.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_sum
import Theorems.hex_6e.hex_07.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_zero
import Theorems.hex_df.hex_87.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_cmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (hR : ZOpRd)
include hR
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
theorem _root_.solution (k r j m : ℕ) (hm : m ≤ r) (hmj : m ≤ j) (u : ℂ) : ZOp (E := E) (AZ k r j m hm hmj u) := by
  classical
  unfold AZ
  refine zop_sum _ (fun c _ => ?_)
  split_ifs
  · exact (zop_qminG hR k r j _ _ u).cmul
      (contDiff_det_of _ (fun a l => contDiff_cZ _ _)).contDiffOn
  · exact zop_zero
end Formalism.FourierDecayAlt.P.WirtingerOperators
