-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.Pj_mul_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:03:43.446602+00:00
-- url     : https://prove2.me/submissions/d04a4611-84e8-4016-9f59-263bd184a51c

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
theorem _root_.solution {ρ σ : M.Ty P} (h : ρ ≠ σ) : Pj d ρ * Pj d σ = 0 := by
  rw [show Pj d σ = d.κ fun ρ' => if ρ' = σ then 1 else 0 from rfl, Pj_kap]
  simp [h]
end Formalism.FourierDecayAlt.P.NFx4.NO
