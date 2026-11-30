-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.swap_cycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:44.114362+00:00
-- url     : https://prove2.me/submissions/e624fb8d-cba6-41e4-b71a-ae438a594fe8

import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_d5.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Theorems.hex_50.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_swap_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
open SwapLoc
open DivisorCycleSwap
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {V : Ideal (MRingOver F ι)} {n : ℕ} {f t : MRingOver F ι} {α β : K → ℕ}
    (hV : IsProjVarF V (n + 2)) (hf : IsMultiHomog f α) (ht : IsMultiHomog t β) (hfV : f ∉ V)
    (htV : t ∉ V) (hft : ∀ W ∈ divSupp V f, t ∉ W) :
    ((ratDiv V f 1).sum fun W m => m • ratDiv W t 1) =
      (ratDiv V t 1).sum fun W m => m • ratDiv W f 1 := by
  ext Z
  have h := swap_coeff hV hf ht hfV htV hft (Z := Z)
  simp only [Finsupp.sum, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul] at h ⊢
  exact h
end ReciprocityTheory.ChartRestriction.G.AI.I1
