-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.ChartGen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:12.171148+00:00
-- url     : https://prove2.me/submissions/8730d230-d472-42d8-8cd2-7700269bde5f

import Definitions.hex_e8.hex_8c.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfSect
import Definitions.hex_77.hex_cb.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfGen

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
theorem _root_.solution (h1 : ChartOverK) (h2 : ChartGenOn) : ChartGen := by
  intro k _ X _ p N w i hi U hx φ hφ
  exact ⟨chartMor i U hx φ, h1 k p N w i hi U hx φ hφ, h2 k p N w i hi U hx φ hφ⟩
end LateralTheory.EtaleTrace.Cov
