-- Prove2me | solution 1 for Formalism.L2.Theta.col_lift_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:05:52.458984+00:00
-- url     : https://prove2.me/submissions/644e2e2c-0b98-424b-a073-84fdcf3cb45c

import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Theorems.hex_58.hex_92.Thm_Formalism_L2_Theta_col_ok
import Theorems.hex_a0.hex_17.Thm_Formalism_L2_Theta_rank_X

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
variable {X : ThetaX D}
namespace Formalism.L2.Theta
theorem _root_.solution (T : ThetaTied D X) (μ : D.what₂.Tup) (s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ D.R.m) (j : ℕ) (hj : j ≤ D.R.m) :
    ResEta D (T.eChr (X.chrOf μ s)) (D.sp.X j).rank := by
  apply col_ok T μ s h1 h2
  rw [rank_X X j hj]
  exact D.R.k_even.add (D.R.t_odd.add_one.mul_left j)
end Formalism.L2.Theta
