-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.Pj_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:59:51.98651+00:00
-- url     : https://prove2.me/submissions/1c38c419-a7b7-43a2-8bcc-5e677066992f

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_e5.hex_7d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_kap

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
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (ρ : M.Ty P) : Pj d ρ * Pj d ρ = Pj d ρ := by
  rw [show Pj d ρ * Pj d ρ = Pj d ρ * d.κ fun ρ' => if ρ' = ρ then 1 else 0 from rfl, Pj_kap]
  simp
end Formalism.FourierDecayAlt.P.NFx4.NO
