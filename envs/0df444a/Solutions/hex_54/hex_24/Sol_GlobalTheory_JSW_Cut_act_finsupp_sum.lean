-- Prove2me | solution 1 for GlobalTheory.JSW.Cut.act_finsupp_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:09:58.30251+00:00
-- url     : https://prove2.me/submissions/1e3f1dfa-5118-4569-810a-f4e05821bfa5

import Mathlib
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_JSW_Cut_act_finset_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open GlobalTheory.JSW.KirFin
variable {G : Type} [Monoid G]
namespace GlobalTheory.JSW.Cut
theorem _root_.solution {α : Type} (T : α →₀ ℂ) (t : α → ℂ → G →₀ ℂ) (f : G → ℂ) (g : G) :
    act (T.sum t) f g = T.sum fun a c => act (t a c) f g :=
  act_finset_sum _ _ _ _
end GlobalTheory.JSW.Cut
