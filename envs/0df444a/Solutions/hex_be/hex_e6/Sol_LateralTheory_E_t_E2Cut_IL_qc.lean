-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.IL.qc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:11.214754+00:00
-- url     : https://prove2.me/submissions/72cb328f-c637-4503-b00d-7841fe3f0f5f

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut
namespace LateralTheory.E.t_E2Cut
namespace IL
theorem _root_.solution {Z S : Scheme.{0}} {c : Z ⟶ S} (h : IL c) : QuasiCompact c ∧ QuasiSeparated c := by
  obtain ⟨L, u, l, hu, ⟨hl, -⟩, rfl⟩ := h
  exact ⟨inferInstance, inferInstance⟩
end IL
end LateralTheory.E.t_E2Cut
