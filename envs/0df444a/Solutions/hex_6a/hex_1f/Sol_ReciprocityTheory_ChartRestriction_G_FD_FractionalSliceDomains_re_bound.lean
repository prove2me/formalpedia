-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains.re_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:52.09222+00:00
-- url     : https://prove2.me/submissions/febef002-603f-4083-8536-d68a749de81a

import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_73.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FractionalSliceDomains

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex MajorantConjugateTransfer TwoSidedBoostBounds
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
variable {r : ℕ} (X : Data E r)
variable {ξ : Fin r → E} {x : Frame X.Ψ r} {n : ℕ} (ω : Module.Basis (Fin n) ℝ (X.Ψ → ℝ))
namespace ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
theorem _root_.solution (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (τ : X.Ψ) :
    |∑ j, u j * ω j τ| ≤ Bω X ω := by
  unfold Bω
  calc |∑ j, u j * ω j τ| ≤ ∑ j, |u j * ω j τ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |ω j τ| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (hu j).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hu j).2
    _ ≤ ∑ τ' : X.Ψ, ∑ j, |ω j τ'| :=
        Finset.single_le_sum (f := fun τ' => ∑ j, |ω j τ'|)
          (fun τ' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ τ)
end ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
