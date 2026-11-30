-- Prove2me | solution 1 for GlobalTheory.DepthRadii.coeff_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:52:52.081102+00:00
-- url     : https://prove2.me/submissions/9a0699ef-346f-44a2-8101-15cc2918a61c

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthRadii
noncomputable section
variable {C : Type} [Field C] {d M : ℕ}
namespace GlobalTheory.DepthRadii
theorem _root_.solution {p : ℕ} {c : Fin d → ℕ → Fin d → C} (hc0 : ∀ a, c a 0 = Pi.single a 1)
    (z t : Fin d → MvPowerSeries (Fin M) C) (b : Fin d) (α : Fin M →₀ ℕ) :
    coeff α (Phi p c z t b) = coeff α (z b) - ∑ n ∈ Finset.range (Finsupp.degree α),
      ∑ a, c a (n + 1) b * coeff α (t a ^ (p ^ (n + 1))) := by
  have hl : coeff α (lgSum p c t b) = ∑ n ∈ Finset.range (Finsupp.degree α + 1),
      ∑ a, c a n b * coeff α (t a ^ (p ^ n)) := rfl
  have h0 : ∑ a, c a 0 b * coeff α (t a ^ (p ^ 0)) = coeff α (t b) := by
    simp only [hc0, pow_zero, pow_one, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Phi, map_add, map_sub, hl, Finset.sum_range_succ', h0]
  ring
end GlobalTheory.DepthRadii
