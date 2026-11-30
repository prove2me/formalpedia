-- Prove2me | solution 1 for LateralTheory.KummerTheory.evLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:36.469207+00:00
-- url     : https://prove2.me/submissions/087f6fcd-78ac-4613-8ea9-b965ddd3037d

import Definitions.hex_1b.hex_f6.Def_Development_EtaleCohomology_KummerTheory_DictPf
import Definitions.hex_e7.hex_47.Def_Development_EtaleCohomology_KummerTheory_DictPfEv
import Theorems.hex_c9.hex_0b.Thm_LateralTheory_KummerTheory_ev_add
import Theorems.hex_f2.hex_59.Thm_LateralTheory_KummerTheory_ev_neg
import Theorems.hex_9a.hex_a3.Thm_LateralTheory_KummerTheory_ev_res
import Theorems.hex_96.hex_a0.Thm_LateralTheory_KummerTheory_ev_pre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution : EvLin := fun R _ E I n =>
  ⟨fun α β p s h U x => ⟨ev_add R α β p s h U x, ev_neg R α p s h U x⟩,
   fun α p s h V U g x => ev_res R α p s h V U g x,
   fun f α p s h U x => ev_pre R f α p s h U x⟩
end LateralTheory.KummerTheory
