-- Prove2me | solution 1 for Formalism.L2.G.TwTie0.clsAt0_twLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:12:42.698575+00:00
-- url     : https://prove2.me/submissions/a8b7cca4-d222-47aa-94b3-4d26245bed76

import Definitions.hex_15.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_LatticeMultiplicityLemmas_LatticeMultiplicityCheck_Retype
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Theorems.hex_a1.hex_3d.Thm_Formalism_L2_G_TwTie0_clsAt0_of_gatIs
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.TwTie0
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G.TwTie0
theorem _root_.solution (D : D7) (H : LevelData D) (hG : ∀ u w h, GatIs D H u w h)
    (e : ∀ u μ, (D.mem u).C.cls 0 ≃ (D.chTw u μ).cls 0) {Gl : LatInst D} (Wl : WeilJacquetShalikaLaw.TwLoc D Gl) (μ : D.what₂.Tup)
    (u : D.what₂.Word) (w : D.what₂.places.Pl) (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    Nonempty (ClsAt0 D u μ w h ((Wl.Yt μ).Lv u w h)) :=
  clsAt0_of_gatIs D H u w h (hG u w h) μ (e u μ) _
end Formalism.L2.G.TwTie0
