-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.isProjVarF_of_mem_divSupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:26:01.334419+00:00
-- url     : https://prove2.me/submissions/e1592d79-6701-4add-b6be-232e5e64381e

import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_f9.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LengthCokerEqKerAddDimOneOrderSum
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Theorems.hex_45.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cyc_dim_quot_minimal_add_one
import Theorems.hex_68.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cyc_isMultiHomogIdeal_of_mem_minimalPrimes
import Theorems.hex_97.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cyc_withBot_eq_of_add_one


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
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {V W : Ideal (MRingOver F ι)} {n : ℕ} {f : MRingOver F ι}
    {α : K → ℕ} (hV : IsProjVarF V (n + 1)) (hf : IsMultiHomog f α) (hfV : f ∉ V)
    (hW : W ∈ divSupp V f) : IsProjVarF W n := by
  obtain ⟨⟨hVp, hVh, -⟩, hVdim⟩ := hV
  obtain ⟨hWmin, hWrel⟩ := hW
  have hWmh : IsMultiHomogIdeal W := cyc_isMultiHomogIdeal_of_mem_minimalPrimes hVh hf hWmin
  have h1 := cyc_dim_quot_minimal_add_one hfV hWmin (fun h => by
    rw [hVdim] at h
    exact ENat.natCast_ne_top _ (WithBot.coe_injective h))
  rw [hVdim] at h1
  exact ⟨⟨hWmin.1.1, hWmh, hWrel⟩, cyc_withBot_eq_of_add_one
    (by rw [h1, show n + 1 + Fintype.card K = n + Fintype.card K + 1 by omega])⟩
end ReciprocityTheory.ChartRestriction.G.AI.I1
