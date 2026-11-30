-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_NP_le_c03d0bb62e0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:37:00.777292+00:00
-- url     : https://prove2.me/submissions/9c2ef479-b135-4aac-b682-726dabcf6f51

import Definitions.hex_01.hex_37.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColE
import Definitions.hex_75.hex_07.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical Module
variable {D : D7} (c : LatCmp D) {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (u w hg) : NP X Y K u w hg ≤ (D.gat u w hg).M ⊓ Y.Vram u w hg := by
  intro F hF
  unfold NP at hF
  obtain ⟨⟨-, h2⟩, h3⟩ := hF
  refine ⟨?_, h3⟩
  obtain ⟨F0, hF0, rfl⟩ := h2
  exact Submodule.smul_mem _ _ hF0
end Formalism.BasicNotions.Examples₂.NZ
