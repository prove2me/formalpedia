-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.IsLine.bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:43:26.29404+00:00
-- url     : https://prove2.me/submissions/b436185d-31a4-4cb1-af38-7cbe12ed75f2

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
namespace IsLine
theorem _root_.solution {L S L' S' : Scheme.{0}} {l : L ⟶ S} (h : IsLine l) {a : L' ⟶ L} {l' : L' ⟶ S'} {t : S' ⟶ S}
    (w : IsPullback a l' l t) : IsLine l' := by
  obtain ⟨h1, f, hf⟩ := h
  refine ⟨MorphismProperty.of_isPullback w h1, a ≫ f, ?_⟩
  have := w.paste_horiz hf
  rwa [terminal.comp_from] at this
end IsLine
end LateralTheory.E.t_E2Cut
