-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismSpan.dc_tcup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:26:14.288714+00:00
-- url     : https://prove2.me/submissions/27c8881f-b697-4e84-8db8-5ef2daa6dd29

import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
import Definitions.hex_4b.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanCup
import Theorems.hex_e0.hex_43.Thm_P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_tail_eq__68bf0053815d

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
variable {P : Type} [Group P]
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
theorem _root_.solution (l : Additive P →+ ℝ) {n : ℕ} (e : (Fin (n + 1) → P) → ℝ) :
    dc (tcup l e) = -tcup l (dc e) := by
  funext y
  simp [dc, tcup, Fin.sum_univ_succ, tail_eq']
  simp only [pow_succ, mul_add, Finset.mul_sum, neg_add, ← Finset.sum_neg_distrib]
  ring_nf
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
