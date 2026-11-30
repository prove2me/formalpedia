-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.subst_coeff_totalDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:29.458414+00:00
-- url     : https://prove2.me/submissions/e744129a-42e4-4178-a194-546c71aa38d8

import Mathlib
import Definitions.hex_69.hex_b4.Def_Lemmata_GeneralBFactMore_Imports
import Definitions.hex_ba.hex_a0.Def_Lemmata_FirstBlockLemmaA_Imports
import Definitions.hex_7b.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodD
import Theorems.hex_55.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_subst_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial
noncomputable section
variable {k : Type*} [Field k]
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution {r : ℕ} (lam : Fin r → k) (F : MvPolynomial (Fin (r + 1)) k) :
    (subst lam F).coeff F.totalDegree =
      C (eval (Fin.cons (1 : k) lam) (homogeneousComponent F.totalDegree F)) := by
  classical
  rw [show subst lam F = ∑ v ∈ F.support, subst lam (monomial v (coeff v F)) by
    rw [← map_sum, ← F.as_sum]]
  rw [homogeneousComponent_apply, map_sum, map_sum, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : Finsupp.degree m ≤ F.totalDegree := le_totalDegree hm
  split_ifs with hd
  · rw [← hd]; exact (subst_monomial lam m _).2
  · have hlt : Finsupp.degree m < F.totalDegree := lt_of_le_of_ne hle hd
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((subst_monomial lam m _).1.trans_lt hlt)
end ReciprocityTheory.ChartRestriction.G.Geo
