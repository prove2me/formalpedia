-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.isKaehler_hessAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:33.57259+00:00
-- url     : https://prove2.me/submissions/495f0583-547d-4403-9bf6-afb232f036ad

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_ac.hex_6b.Thm_GlobalTheory_L2Kaehler_contDiffOn_wd
import Theorems.hex_56.hex_a2.Thm_GlobalTheory_L2Kaehler_contDiffOn_wdb
import Theorems.hex_d7.hex_55.Thm_GlobalTheory_L2Kaehler_posDef_cHess
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_28.hex_31.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_levi_transfer
import Theorems.hex_53.hex_01.Thm_ReciprocityTheory_L2DbarEstimates_comm_wd_wd
import Theorems.hex_06.hex_9b.Thm_ReciprocityTheory_L2DbarEstimates_wd_congr

section
open Filter Topology Set
open scoped ContDiff
namespace ReciprocityTheory.L2DbarEstimates
private theorem p2mOriginal_wd_congr (n : ℕ) (j : Fin n) (g₁ g₂ : V n → ℂ) (y : V n) (h : g₁ =ᶠ[𝓝 y] g₂) :
    wd n j g₁ y = wd n j g₂ y := by
  simp only [wd, h.fderiv_eq]
#print axioms p2mOriginal_wd_congr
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
theorem _root_.solution (A : WeightedAtlas n Y ι La) (la : La) {f : Y → ℝ} (hf : A.SmoothFn f)
    (hpos : ∀ i y, y ∈ (A.chart i).source → ∀ ξ : Fin n → ℂ, ξ ≠ 0 →
      0 < A.leviAt i (fun x => A.ph la i x + f x) y ξ) :
    IsKaehler A (fun i y => A.hessAt i (fun x => A.ph la i x + f x) y) := by
  have hR : ∀ i, ContDiffOn ℝ ∞ (fun v => A.ph la i ((A.chart i).symm v) + f ((A.chart i).symm v))
      (A.chart i).target := fun i => (A.smooth_ph la i).add (hf i)
  set g : ι → V n → ℂ := fun i v =>
    ((A.ph la i ((A.chart i).symm v) + f ((A.chart i).symm v) : ℝ) : ℂ) with hg
  have hC : ∀ i, ContDiffOn ℝ ∞ (g i) (A.chart i).target := fun i =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hR i)
  have hE : ∀ i j k, ∀ v ∈ (A.chart i).target,
      A.hessAt i (fun x => A.ph la i x + f x) ((A.chart i).symm v) j k =
        wd n j (wdb n k (g i)) v := fun i j k v hv => by
    simp only [WeightedAtlas.hessAt, cHess, Matrix.of_apply, (A.chart i).right_inv hv, hg]
  refine ⟨fun i j k => ?_, fun i y hy => ?_, fun i j y hi hj ξ => ?_, fun i v hv j k l => ?_⟩
  · exact (contDiffOn_wd (A.chart i).open_target
      (contDiffOn_wdb (A.chart i).open_target (hC i) k) j).congr (hE i j k)
  · exact posDef_cHess (((hR i).contDiffAt ((A.chart i).open_target.mem_nhds
      ((A.chart i).map_source hy))).of_le (by norm_cast)) (hpos i y hy)
  · exact A.levi_transfer la f hf i j hi hj ξ
  · have hn := (A.chart i).open_target.mem_nhds hv
    rw [_root_.ReciprocityTheory.L2DbarEstimates.p2mOriginal_wd_congr n _ _ _ _ (Filter.eventuallyEq_of_mem hn (hE i j k)),
      _root_.ReciprocityTheory.L2DbarEstimates.p2mOriginal_wd_congr n _ _ _ _ (Filter.eventuallyEq_of_mem hn (hE i l k))]
    exact comm_wd_wd _ _ (((contDiffOn_wdb (A.chart i).open_target (hC i) k).contDiffAt hn).of_le
      (by norm_cast)) l j
end GlobalTheory.L2Kaehler
