-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.star_torus_x0
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:13.761498+00:00
-- url     : https://prove2.me/submissions/33692ff1-2f35-4446-87fa-ca76490e13e6

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Theorems.hex_68.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutHL_hpart1_SS
import Theorems.hex_b5.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutHL_hpart2_SS
import Theorems.hex_62.hex_10.Thm_Formalism_FourierDecayAlt_P_CutHL_rdV_torus
import Theorems.hex_31.hex_1d.Thm_Formalism_FourierDecayAlt_P_CutHL_starTorus_id
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {k r j : ℕ}
theorem solution : ConjugateTorusDirectionAtBasePoint := by
  intro E _ _ k r j hj Dm Ψ Z τ γ hD hS hZ hτ hγ hx
  show EabH (Hpk k r) _ _ Ψ _ = _
  unfold EabH
  rw [hpart1_SS hj, hpart2_SS hj, rdV_torus E hj Dm Ψ Z τ γ hS hZ hτ hγ hx,
    rdV_torus E hj Dm Ψ Z τ γ hS hZ hτ hγ hx]
  unfold PBP.dzb
  exact starTorus_id _ τ
