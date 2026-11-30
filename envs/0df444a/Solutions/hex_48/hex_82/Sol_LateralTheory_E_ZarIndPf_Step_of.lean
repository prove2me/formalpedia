-- Prove2me | solution 1 for LateralTheory.E.ZarIndPf.Step_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:28.340172+00:00
-- url     : https://prove2.me/submissions/ab0fb844-9cf5-4fe0-8cc7-47e1dea77ef2

import Definitions.hex_20.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkGerm
import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf
open LateralTheory LateralTheory.E LateralTheory.E.ZarIndPf
namespace LateralTheory.E.ZarIndPf
theorem _root_.solution (h1 : InjStep) (h2 : SurjStep) : Step := by
  intro hM hH q Y X S f p _ _ _ _ _ _ hq i n hg hb U hU
  exact ⟨h1 hM hH q f p hq i n hg hb U hU, h2 hM hH q f p hq i n hg hb (h1 hM hH q f p hq i n hg hb) U hU⟩
end LateralTheory.E.ZarIndPf
