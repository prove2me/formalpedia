-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.tcoordFB_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:36.59206+00:00
-- url     : https://prove2.me/submissions/d1acb854-cde7-4ce1-942d-d895386c692f

import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValL
import Definitions.hex_5b.hex_bf.Def_Formalism_LocalToGlobal_CharacterGerms_UncurryLogConstantCoeff
import Definitions.hex_c3.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieP_TCoord
import Theorems.hex_50.hex_ab.Thm_Formalism_L2_FormalSeriesBounds_TCoord_tcoord_abs
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_25.hex_eb.Thm_Formalism_L2_FormalSeriesBounds_FormalGermZero_sys_P


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : AllFB fun _ _ V _ _ _ _ X => ∀ Hc : ∀ g, X.CartHyp V g, RawChart.TCoordSt Hc := by
  unfold AllFB
  intro C _ _ V O _ _ dd Y d _ I _ p H S t ht g c
  obtain ⟨w, hwI, hw⟩ := p.u_sat g
  obtain ⟨P, hP0, hPI, hPlin, hPt⟩ := FormalGermZero.sys_P Y p (H g) (S g)
  exact TCoord.tcoord_abs (Y.raw p) g w hwI hw (S g).tan (S g).unimod P hP0 hPI hPlin (t g) (ht g).1
    (hPt (t g) (ht g)) c
end Formalism.L2.FormalSeriesBounds
