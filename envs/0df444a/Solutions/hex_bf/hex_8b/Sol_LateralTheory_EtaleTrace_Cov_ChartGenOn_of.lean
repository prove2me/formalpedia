-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.ChartGenOn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:28.523011+00:00
-- url     : https://prove2.me/submissions/49df715b-f081-4c64-9233-58a78ac9483c

import Definitions.hex_77.hex_cb.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfGen
import Definitions.hex_20.hex_a8.Def_Development_EtaleCohomology_EtaleTrace_ChartGenOnPfCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (h1 : ChartGenMem) (h2 : ChartGenVal) : ChartGenOn := by
  intro k _ X _ p N w i hi U hx φ hφ hη n hn f hf
  exact ⟨h1 k p N w i hi U hx φ hφ hη n hn f hf, fun m g hg h => h2 k p N w i hi U hx φ hφ hη n hn f hf m g hg h⟩
end LateralTheory.EtaleTrace.Cov
