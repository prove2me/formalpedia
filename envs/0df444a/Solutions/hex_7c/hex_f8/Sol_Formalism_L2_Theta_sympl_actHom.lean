-- Prove2me | solution 1 for Formalism.L2.Theta.sympl_actHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:29:24.363586+00:00
-- url     : https://prove2.me/submissions/2e7a351d-a1e6-4804-90bd-2109315b2723

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Theorems.hex_6f.hex_7e.Thm_Formalism_L2_Theta_hHom_actHom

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
namespace Formalism.L2.Theta
theorem _root_.solution (V W : HSp D) (g : GA D V) (h : GA D W) (x y : WA V W) :
    sympl V W (actHom V W g h x) (actHom V W g h y) = sympl V W x y := by
  unfold sympl
  rw [hHom_actHom]
end Formalism.L2.Theta
