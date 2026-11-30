-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.B6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:21:28.046221+00:00
-- url     : https://prove2.me/submissions/4706c205-9069-4d7b-b294-e706f3b00c6c

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_9c.hex_c5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_diagonal
import Theorems.hex_ba.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_diag_GxB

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
theorem _root_.solution (hRel : d.Rel) (Y : ℂ) (ρ : M.Ty P) :
    Pj d ρ * d.QQ Y 1 1 * Pj d ρ = M.xC P ρ Y • (d.L.GG * Pj d ρ) := by
  have h := diag_GxB hRel Y ρ (B := 1) (fun f => Commute.one_right _)
  simpa [normal_form_diagonal] using h
end Formalism.FourierDecayAlt.P.NFx4.NO
