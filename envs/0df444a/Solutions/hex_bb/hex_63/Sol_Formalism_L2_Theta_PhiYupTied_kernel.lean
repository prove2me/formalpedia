-- Prove2me | solution 1 for Formalism.L2.Theta.PhiYupTied.kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:17:14.088277+00:00
-- url     : https://prove2.me/submissions/db40bb2a-80f6-4667-b8bf-377f74e49fa5

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Theorems.hex_1b.hex_ee.Thm_Formalism_L2_Theta_rank_Y_ne
import Theorems.hex_d7.hex_87.Thm_Formalism_L2_Theta_row_lift_ok
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
namespace Formalism.L2.Theta
namespace PhiYupTied
theorem _root_.solution {Wl : WeilTied D X T} (h : PhiYupTied Wl) (μ : D.what₂.Tup) (j : ℕ) (hj : j < D.R.m)
    (g : GA D (D.sp.Y (j + 1))) (k : GA D (D.sp.Y j)) :
    Wl.evS _ _ (Wl.om _ _ (X.carY μ (j + 1) j) (X.carY μ (j + 1) (j + 1)) (k, g) (X.PhiYup μ j)) 0 =
      Wl.evS _ _ (Wl.om _ _ (X.carY μ (j + 1) (j + 1)) (X.carY μ (j + 1) j) (g, k) (X.PhiY μ j)) 0 := by
  have s := Wl.om_swap _ _ (X.carY μ (j + 1) (j + 1)) (X.carY μ (j + 1) j) (rank_Y_ne X j hj)
    (row_lift_ok T μ (j + 1) (by omega) hj (j + 1) hj) (row_lift_ok T μ (j + 1) (by omega) hj j hj.le)
    g k (X.PhiY μ j) (X.PhiYup μ j) (h μ j hj) 0
  rwa [Matrix.transpose_zero] at s
end PhiYupTied
end Formalism.L2.Theta
