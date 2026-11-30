-- Prove2me | solution 1 for GlobalTheory.SubrepTopBot.subrep_top_toSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:38:26.387961+00:00
-- url     : https://prove2.me/submissions/8ac722dd-99f0-4716-bd7f-2ad9ae1f970e

import Mathlib
import Definitions.hex_f5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubrepTopToSubmodule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SubrepTopBot
open Representation
namespace GlobalTheory.SubrepTopBot
theorem _root_.solution {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : (⊤ : Subrepresentation ρ).toSubmodule = ⊤ := rfl
end GlobalTheory.SubrepTopBot
