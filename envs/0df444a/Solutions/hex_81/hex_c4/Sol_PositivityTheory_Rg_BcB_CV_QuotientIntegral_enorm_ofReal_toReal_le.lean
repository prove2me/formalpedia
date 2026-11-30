-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.QuotientIntegral.enorm_ofReal_toReal_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:48:32.489544+00:00
-- url     : https://prove2.me/submissions/325b4691-d391-4d86-a552-df21e5e133fe

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_37.hex_89.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_LintegralIndicatorNeTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.Tf.Loc
open scoped Pointwise ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV
open PositivityTheory.Rg.BcB.CV.QuotientIntegral
namespace PositivityTheory.Rg.BcB.CV.QuotientIntegral
theorem _root_.solution (r : ℝ≥0∞) : ‖((r.toReal : ℝ) : ℂ)‖ₑ ≤ r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le
end PositivityTheory.Rg.BcB.CV.QuotientIntegral
