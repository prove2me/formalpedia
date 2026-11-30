-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.mp_inv_W_sk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:42:24.984704+00:00
-- url     : https://prove2.me/submissions/31a35ad4-4dc8-47e1-838d-33aabd931a75

import Definitions.hex_ce.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FdegOfSchur
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_c8.hex_8d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfUnfold
import Theorems.hex_2d.hex_01.Thm_Formalism_FourierDecayAlt_P_S3dx6_measurePreserving_invM_of_isHaarOn
import Theorems.hex_25.hex_87.Thm_P2M_Formalism_MainNotions_BridgeLemma__hu_haarUp_dec7df511950


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) {μ : Measure (Mt k r)}
    (h : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μ) :
    MeasurePreserving (Formalism.FourierDecayAlt.P.B7.invM (k := k) (r := r)) μ μ :=
  Formalism.FourierDecayAlt.P.S3dx6.measurePreserving_invM_of_isHaarOn (Formalism.MainNotions.BridgeLemma₃.hu_haarUp.1 k r z μ hz hT h)
end Formalism.MainNotions.S.Pv.AmpDDPf
