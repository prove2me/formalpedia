-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_divCycle_eq_zero_of_lt_two_494966552092
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:31.403162+00:00
-- url     : https://prove2.me/submissions/45cd8daf-d7a9-46d6-bee0-09ffc4a5a668

import Mathlib
import Definitions.hex_f0.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwapCyclesArith
import Definitions.hex_49.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwap
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_9d.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSwapCycles
import Theorems.hex_50.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_mem_divSupp_of_ne_zero_0327083d8eb6
import Theorems.hex_4e.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_card_le_dim
import Theorems.hex_98.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_Geo_dim_quot_minimal_add_one
import Theorems.hex_d1.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_of_mem_minimalPrimes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
  ReciprocityTheory.ChartRestriction.G.AI.I1.SwapLoc
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
theorem _root_.solution {P W : Ideal (MRing ι)} [P.IsPrime] {b b' : MRing ι}
    {c c' : K → ℕ} {d : ℕ} (hPmh : IsMultiHomogIdeal P)
    (hPd : ringKrullDim (MRing ι ⧸ P) = ((d + Fintype.card K : ℕ) : WithBot ℕ∞)) (hd : d < 2)
    (hb : IsMultiHomog b c) (hb' : IsMultiHomog b' c') (hbP : b ∉ P) (hW : W ∈ divSupp P b)
    (hb'W : b' ∉ W) : divCycle W b' = 0 := by
  classical
  ext U
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  have hU := mem_divSupp_of_ne_zero hne
  haveI := hW.1.1.1
  have hWmh := isMultiHomogIdeal_of_mem_minimalPrimes hPmh hb hW.1
  have hUmh := isMultiHomogIdeal_of_mem_minimalPrimes hWmh hb' hU.1
  have h1 := dim_quot_minimal_add_one P W b hbP hW.1
  have h2 := dim_quot_minimal_add_one W U b' hb'W hU.1
  have h3 := ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.card_le_dim hU.1.1.1 hUmh hU.2
  have h4 : ((Fintype.card K + 2 : ℕ) : WithBot ℕ∞) ≤ ((d + Fintype.card K : ℕ) : WithBot ℕ∞) :=
    calc ((Fintype.card K + 2 : ℕ) : WithBot ℕ∞)
        = ((Fintype.card K : ℕ) : WithBot ℕ∞) + 1 + 1 := by push_cast; rw [add_assoc]; rfl
      _ ≤ ringKrullDim (MRing ι ⧸ U) + 1 + 1 := by gcongr
      _ = ringKrullDim (MRing ι ⧸ P) := by rw [h2, h1]
      _ = _ := hPd
  have h5 : Fintype.card K + 2 ≤ d + Fintype.card K := by exact_mod_cast h4
  omega
end GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
