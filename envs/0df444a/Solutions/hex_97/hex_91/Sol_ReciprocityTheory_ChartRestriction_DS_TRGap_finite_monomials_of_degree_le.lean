-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.finite_monomials_of_degree_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:25:26.616022+00:00
-- url     : https://prove2.me/submissions/7e79a52f-0009-4c4d-b44d-6c9658240b42

import Definitions.hex_1f.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DiracSquareMemLayer
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_a9.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TotalDegreeBindLeOfLinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (d : ℕ) : {m : EntIdx n →₀ ℕ | (m.sum fun _ e => e) ≤ d}.Finite := by
  have h1 : {f : EntIdx n →₀ ℕ | ∀ a, f a ≤ d}.Finite :=
    (Set.Finite.pi' fun _ ↦ Set.finite_le_nat _).preimage DFunLike.coe_injective.injOn
  exact h1.subset fun m hm i ↦ (eq_or_ne (m i) 0).elim
    (fun h ↦ h.trans_le d.zero_le) fun h ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) <| Finsupp.mem_support_iff.mpr h).trans hm
end ReciprocityTheory.ChartRestriction.DS.TRGap
