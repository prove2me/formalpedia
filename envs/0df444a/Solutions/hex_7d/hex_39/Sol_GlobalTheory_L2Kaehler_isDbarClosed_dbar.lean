-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.isDbarClosed_dbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:12:24.60459+00:00
-- url     : https://prove2.me/submissions/e35f22cc-ca16-4ef1-8268-4013247e5a22

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_2f.hex_af.Thm_GlobalTheory_L2Kaehler_dbar_symm
import Theorems.hex_98.hex_a5.Thm_ReciprocityTheory_L2DbarEstimates_comm_wdb_wdb
import Theorems.hex_f9.hex_23.Thm_ReciprocityTheory_L2DbarEstimates_wdb_congr

section
open Filter Topology Set
open scoped ContDiff
namespace ReciprocityTheory.L2DbarEstimates
private theorem p2mOriginal_wdb_congr (n : ℕ) (j : Fin n) (g₁ g₂ : V n → ℂ) (y : V n) (h : g₁ =ᶠ[𝓝 y] g₂) :
    wdb n j g₁ y = wdb n j g₂ y := by
  simp only [wdb, h.fderiv_eq]
#print axioms p2mOriginal_wdb_congr
end ReciprocityTheory.L2DbarEstimates
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.L2Kaehler
open MeasureTheory Filter Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]
namespace GlobalTheory.L2Kaehler
theorem _root_.solution (A : WeightedAtlas n Y ι La) {la : La} {u : ι → Y → ℂ}
    (hu : A.IsSSec la u) : IsDbarClosed A (dbar A u) := by
  intro i w hw k l
  have hn := (A.chart i).open_target.mem_nhds hw
  rw [_root_.ReciprocityTheory.L2DbarEstimates.p2mOriginal_wdb_congr n _ _ _ _ (Filter.eventuallyEq_of_mem hn (dbar_symm A u i k)),
    _root_.ReciprocityTheory.L2DbarEstimates.p2mOriginal_wdb_congr n _ _ _ _ (Filter.eventuallyEq_of_mem hn (dbar_symm A u i l))]
  exact comm_wdb_wdb _ _ (((hu.1 i).contDiffAt hn).of_le (by norm_cast)) l k
end GlobalTheory.L2Kaehler
