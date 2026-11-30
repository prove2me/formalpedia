-- Prove2me | solution 1 for LateralTheory.E.FibCovPf.qaic_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:54:56.016099+00:00
-- url     : https://prove2.me/submissions/9580d6ca-1e4d-44e3-a6f1-77b1953c3798

import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
import Definitions.hex_38.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_FibCovPf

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
open LateralTheory LateralTheory.E LateralTheory.E.FibCovPf
open LateralTheory.E.t_E2Cut LateralTheory.E.LineHighPf
namespace LateralTheory.E.FibCovPf
theorem _root_.solution {q : ℕ} {W W' : Scheme.{0}} (e : W ≅ W') (h : QAIC q W') : QAIC q W := by
  obtain ⟨B, i1, i2, I, hB, hq, ⟨e'⟩⟩ := h
  exact ⟨B, i1, i2, I, hB, hq, ⟨e ≪≫ e'⟩⟩
end LateralTheory.E.FibCovPf
