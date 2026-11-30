-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismSpan.dc_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:06:24.823512+00:00
-- url     : https://prove2.me/submissions/d46e2646-bb1a-427b-91cb-4cc5863a5aa6

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_71.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcCons
import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {Y : Type}
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
theorem _root_.solution {m : ℕ} (F G : (Fin (m + 1) → Y) → ℝ) : dc (F + G) = dc F + dc G := by
  funext y; simp only [dc, Pi.add_apply, mul_add, Finset.sum_add_distrib]
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
