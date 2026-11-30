-- Prove2me | solution 1 for Formalism.L2.Theta.resEta_parity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:17:37.108222+00:00
-- url     : https://prove2.me/submissions/878c4105-034b-407a-b4e3-a56d52cda218

import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Theorems.hex_bd.hex_c2.Thm_Formalism_L2_Theta_eta_pow_parity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {χ χ' : (AE D)ˣ →* Circle} {n m : ℕ}
namespace Formalism.L2.Theta
theorem _root_.solution (h : ResEta D χ n) (e : n % 2 = m % 2) : ResEta D χ m := by
  refine ⟨h.1, fun η hη b => ?_⟩
  rw [h.2 η hη b]
  exact eta_pow_parity hη b e
end Formalism.L2.Theta
