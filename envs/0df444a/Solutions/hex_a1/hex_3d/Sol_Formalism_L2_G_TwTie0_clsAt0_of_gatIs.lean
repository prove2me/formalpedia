-- Prove2me | solution 1 for Formalism.L2.G.TwTie0.clsAt0_of_gatIs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:21:38.332485+00:00
-- url     : https://prove2.me/submissions/756f50f0-8e2e-4066-8fc1-808252e670ad

import Definitions.hex_15.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_LatticeMultiplicityLemmas_LatticeMultiplicityCheck_Retype
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Theorems.hex_ac.hex_1e.Thm_Formalism_L2_G_TwTie0_class_local_of_eq
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_56.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dom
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
theorem _root_.solution (D : D7) (H : LevelData D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (hG : GatIs D H u w h) (μ : D.what₂.Tup)
    (e : (D.mem u).C.cls 0 ≃ (D.chTw u μ).cls 0) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl) :
    Nonempty (ClsAt0 D u μ w h Lv) := by
  obtain ⟨W, Qq, O, Kf, _, _, _, _, _, _, _, _, _, _, n', ι, σ, j, w0, hS, nV, r, m, lam0, dom, hk, I, ψ, e', hH, heq⟩ := hG
  obtain ⟨c⟩ := class_local_of_eq D H u e hS nV r m lam0 dom hk I ψ e' hH (D.gat u w h) heq
  exact ⟨c.toAt0 Lv⟩
end Formalism.L2.G.TwTie0
