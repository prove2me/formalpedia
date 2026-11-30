-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.GxB_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:00:22.386176+00:00
-- url     : https://prove2.me/submissions/80a6ff09-5c18-42b8-baa3-50938001335b

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_09.hex_e4.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_comm
import Theorems.hex_37.hex_fd.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_GG
import Theorems.hex_58.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (hRel : d.Rel) (Y : ℂ) {B : A} (hB : ∀ f, Commute (d.κ f) B) (f : M.Ty P → ℂ) :
    Commute (d.κ f) (d.L.GG * d.x Y * B) :=
  ((kap_GG hRel f).mul_right (kap_comm d f _)).mul_right (hB f)
end Formalism.FourierDecayAlt.P.NFx4.NO
