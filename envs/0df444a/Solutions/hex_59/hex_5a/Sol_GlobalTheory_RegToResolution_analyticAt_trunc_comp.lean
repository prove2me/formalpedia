-- Prove2me | solution 1 for GlobalTheory.RegToResolution.analyticAt_trunc_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:37:58.549222+00:00
-- url     : https://prove2.me/submissions/ab7fc189-41de-441e-bc72-4932f8b4fcba

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Theorems.hex_0a.hex_79.Thm_ReciprocityTheory_AnForm_M_holoMap_preimage_mem_nhds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RegToResolution
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.TruncCoord
open scoped ENNReal
noncomputable section
namespace GlobalTheory.RegToResolution
theorem _root_.solution {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : FinHolAtlas d X) (Z : Set X) (ψ : OpenPartialHomeomorph X (Fin d → ℂ))
    (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (j : Fin B.n) (w : Fin n → ℂ)
    (hψ : IsStraightening A Z n ψ) (hw : w ∈ (B.chart j).target)
    (hwψ : μ ((B.chart j).symm w) ∈ ψ.source) :
    AnalyticAt ℂ (fun w' => truncCoord n d (ψ (μ ((B.chart j).symm w')))) w := by
  obtain ⟨k, hk⟩ := A.cover (μ ((B.chart j).symm w))
  have hh : AnalyticAt ℂ (A.chart k ∘ μ ∘ (B.chart j).symm) w := hμ.2 j k w ⟨hw, hk⟩
  have hψk : AnalyticAt ℂ (ψ ∘ (A.chart k).symm) ((A.chart k ∘ μ ∘ (B.chart j).symm) w) :=
    (hψ.2.1 k).1 _ ⟨(A.chart k).map_source hk, by
      simp only [Function.comp_apply, Set.mem_preimage, (A.chart k).left_inv hk]; exact hwψ⟩
  have hc : AnalyticAt ℂ (truncCoord n d ∘ (ψ ∘ (A.chart k).symm) ∘ (A.chart k ∘ μ ∘ (B.chart j).symm)) w :=
    (truncCoord n d).analyticAt _ |>.comp (hψk.comp hh)
  refine hc.congr ?_
  filter_upwards [ReciprocityTheory.AnForm.M.holoMap_preimage_mem_nhds hμ j k hw hk] with w' hw'
  simp only [Function.comp_apply, (A.chart k).left_inv hw'.2]
end GlobalTheory.RegToResolution
