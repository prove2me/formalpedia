-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_boundary.sum_single_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:31:42.219117+00:00
-- url     : https://prove2.me/submissions/e6075489-6233-4c88-a0f5-f8750b660a4a

import Mathlib
import Definitions.hex_a7.hex_68.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemConePtsIffChartIdeal
import Definitions.hex_d0.hex_2b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LocTransfer
import Definitions.hex_da.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsIntersectionFamily
import Definitions.hex_95.hex_12.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlkDegLeTotalDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial Classical
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgp.c_bm_exists_boundary
theorem _root_.solution (q : Σ k, ι k) (a : ℕ) (k : K) :
    ∑ i, (Finsupp.single q a : (Σ k, ι k) →₀ ℕ) ⟨k, i⟩ = if q.1 = k then a else 0 := by
  classical
  obtain ⟨k', i'⟩ := q
  by_cases h : k' = k
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single i']
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro e
      exact hb (eq_of_heq (Sigma.mk.inj_iff.1 e).2).symm
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.single_apply, if_neg]
    intro e
    exact h (Sigma.mk.inj_iff.1 e).1
end PositivityTheory.Xgp.c_bm_exists_boundary
