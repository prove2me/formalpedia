-- Prove2me | solution 1 for LateralTheory.KummerTheory.ContCut.Delta_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:22.407296+00:00
-- url     : https://prove2.me/submissions/bdb9987c-8ddb-41cd-8c07-83454875b9df

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf
import Theorems.hex_de.hex_25.Thm_LateralTheory_KummerTheory_DeltaPf_conn_total
import Theorems.hex_64.hex_f2.Thm_LateralTheory_KummerTheory_DeltaPf_conn_add
import Theorems.hex_c1.hex_bd.Thm_LateralTheory_KummerTheory_DeltaPf_conn_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
open LateralTheory.KummerTheory.DeltaPf
namespace LateralTheory.KummerTheory.ContCut
theorem _root_.solution (hD : Dict) (hG : Glue) (hF : Flasque) : Delta := by
  intro R _ F W U V X a b f g h n
  have tot := fun w => conn_total (F := F) (n := n) hD hG hF h w
  refine ⟨AddMonoidHom.mk' (fun w => Classical.choose (tot w)) (fun w w' =>
    conn_unique hD hG hF h (Classical.choose_spec (tot (w + w')))
      (conn_add hD (Classical.choose_spec (tot w)) (Classical.choose_spec (tot w')))), fun w x => ⟨fun hx =>
    conn_unique hD hG hF h (Classical.choose_spec (tot w)) hx, fun e => e ▸ Classical.choose_spec (tot w)⟩⟩
end LateralTheory.KummerTheory.ContCut
