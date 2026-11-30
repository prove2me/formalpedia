-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.lintegral_chart_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:29:27.244681+00:00
-- url     : https://prove2.me/submissions/5e79927b-2df7-4988-94f7-87b6a46d25cc

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Theorems.hex_47.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_isOpen_ov
import Theorems.hex_fc.hex_7b.Thm_ReciprocityTheory_AnForm_A_lintegral_image_eq_lintegral_normSq_det_mul
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
variable {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
theorem _root_.solution (A : FinHolAtlas e X) {U : Set X} (Φ : Fin e → LocPot X)
    (hU : IsOpen U) (hnn : ∀ j, ∀ y ∈ ov A U j, 0 ≤ locDens A Φ j y)
    (hch : ∀ j k, ∀ y ∈ ov A U j, (A.chart j).symm y ∈ (A.chart k).source →
      locDens A Φ j y = locDens A Φ k (A.chart k ((A.chart j).symm y)) *
        Complex.normSq (ReciprocityTheory.AnForm.A.jacC (A.chart k ∘ (A.chart j).symm) y).det)
    (j k : Fin A.n) (H : X → ENNReal) (hH : ∀ x, x ∉ (A.chart k).source → H x = 0) :
    ∫⁻ y in ov A U j, H ((A.chart j).symm y) * ENNReal.ofReal (locDens A Φ j y) ≤
      ∫⁻ z in ov A U k, H ((A.chart k).symm z) * ENNReal.ofReal (locDens A Φ k z) := by
  set W : Set (Fin e → ℂ) := ov A U k ∩ (A.chart k).symm ⁻¹' (A.chart j).source with hW
  set S : Set (Fin e → ℂ) := ov A U j ∩ (A.chart j).symm ⁻¹' (A.chart k).source with hS
  set τ : (Fin e → ℂ) → (Fin e → ℂ) := A.chart j ∘ (A.chart k).symm with hτd
  have hWo : IsOpen W := by
    have : W = (A.chart k).target ∩ (A.chart k).symm ⁻¹' (U ∩ (A.chart j).source) := by
      ext y
      simp only [hW, ov, Set.mem_inter_iff, Set.mem_preimage]
      tauto
    rw [this]
    exact (A.chart k).isOpen_inter_preimage_symm (hU.inter (A.chart j).open_source)
  have hSo : IsOpen S := by
    have : S = (A.chart j).target ∩ (A.chart j).symm ⁻¹' (U ∩ (A.chart k).source) := by
      ext y
      simp only [hS, ov, Set.mem_inter_iff, Set.mem_preimage]
      tauto
    rw [this]
    exact (A.chart j).isOpen_inter_preimage_symm (hU.inter (A.chart k).open_source)
  have hτ : AnalyticOnNhd ℂ τ W := (A.holo k j).mono fun z hz => ⟨hz.1.1, hz.2⟩
  have hinj : Set.InjOn τ W := fun a ha b hb hab =>
    (A.chart k).symm.injOn ha.1.1 hb.1.1 ((A.chart j).injOn ha.2 hb.2 hab)
  have himg : τ '' W = S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hl : (A.chart j).symm (τ z) = (A.chart k).symm z := (A.chart j).left_inv hz.2
      refine ⟨⟨(A.chart j).map_source hz.2, ?_⟩, ?_⟩
      · show (A.chart j).symm (τ z) ∈ U
        rw [hl]; exact hz.1.2
      · show (A.chart j).symm (τ z) ∈ (A.chart k).source
        rw [hl]; exact (A.chart k).map_target hz.1.1
    · intro hy
      have hl : (A.chart k).symm (A.chart k ((A.chart j).symm y)) = (A.chart j).symm y :=
        (A.chart k).left_inv hy.2
      refine ⟨A.chart k ((A.chart j).symm y), ⟨⟨(A.chart k).map_source hy.2, ?_⟩, ?_⟩, ?_⟩
      · show (A.chart k).symm (A.chart k ((A.chart j).symm y)) ∈ U
        rw [hl]; exact hy.1.2
      · show (A.chart k).symm (A.chart k ((A.chart j).symm y)) ∈ (A.chart j).source
        rw [hl]; exact (A.chart j).map_target hy.1.1
      · show A.chart j ((A.chart k).symm (A.chart k ((A.chart j).symm y))) = y
        rw [hl]; exact (A.chart j).right_inv hy.1.1
  set F : (Fin e → ℂ) → ENNReal := fun y =>
    H ((A.chart j).symm y) * ENNReal.ofReal (locDens A Φ j y) with hF
  have h1 : ∫⁻ y in ov A U j, F y = ∫⁻ y in S, F y := by
    rw [← lintegral_indicator (isOpen_ov A hU j).measurableSet,
      ← lintegral_indicator hSo.measurableSet]
    refine lintegral_congr fun y => ?_
    by_cases hyS : y ∈ S
    · rw [Set.indicator_of_mem hyS, Set.indicator_of_mem hyS.1]
    · rw [Set.indicator_of_notMem hyS]
      by_cases hyV : y ∈ ov A U j
      · rw [Set.indicator_of_mem hyV]
        have : (A.chart j).symm y ∉ (A.chart k).source := fun h => hyS ⟨hyV, h⟩
        simp [hF, hH _ this]
      · rw [Set.indicator_of_notMem hyV]
  rw [h1, ← himg, ReciprocityTheory.AnForm.A.lintegral_image_eq_lintegral_normSq_det_mul τ W hWo hτ hinj F]
  have h2 : ∫⁻ z in W, ENNReal.ofReal (Complex.normSq (ReciprocityTheory.AnForm.A.jacC τ z).det) * F (τ z) =
      ∫⁻ z in W, H ((A.chart k).symm z) * ENNReal.ofReal (locDens A Φ k z) := by
    refine setLIntegral_congr_fun hWo.measurableSet fun z hz => ?_
    have hl : (A.chart j).symm (τ z) = (A.chart k).symm z := (A.chart j).left_inv hz.2
    have hτS : τ z ∈ S := himg ▸ Set.mem_image_of_mem τ hz
    have hd := hch k j z hz.1 hz.2
    have hn := hnn j (τ z) hτS.1
    have hd' : locDens A Φ k z = locDens A Φ j (τ z) *
        Complex.normSq (ReciprocityTheory.AnForm.A.jacC τ z).det := hd
    simp only [hF, hl]
    rw [hd', ENNReal.ofReal_mul hn]
    ring
  rw [h2]
  exact lintegral_mono_set Set.inter_subset_left
end GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
