-- Prove2me | solution 1 for Noba2021.Bridges.finitePositiveMarkPaths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:44:49.843763+00:00
-- url     : https://prove2.me/submissions/70a7b7f0-47d3-4270-9dc2-21d8d43b9f27

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_60.hex_80.Thm_Noba2021_Bridges_independentFirstMarkAtCoreContinuity
import Theorems.hex_ea.hex_33.Thm_Noba2021_Bridges_independentMarkTimeAETransfer
import Theorems.hex_6d.hex_bf.Thm_Noba2021_Bridges_classicalCoreNoPositiveJumpsReal
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] [IsProbabilityMeasure μ]
    (Y : Ω → ℝ≥0 → ℝ) (J : Ξ → ℝ≥0 → ℝ) (T L : Ξ → ℝ)
    (hYm : Measurable Y) (hY : IsLevyProcess (fun t ω => Y ω t) P)
    (hJ : IsLevyProcess (fun t ω => J ω t) R)
    (hTm : AEMeasurable T R) (hLm : AEMeasurable L R)
    (hLaw : R.map (fun ω => (T ω,L ω))=ρ.prod μ)
    (hM : ∀ᵐ w ∂ R, let s := (T w).toNNReal
      0 < T w ∧ L w=J w s ∧ 0 < L w ∧ (∀ t < s,J w t=0))
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
    (N : AvramDividend.Classical.SpectrallyNegativeLevy P.completion F)
    (hN : ∀ᵐ w ∂P.completion, ∀ t,N.X t w=Y w t) :
    ∀ᵐ w ∂P.prod R,
      let s := (T w.2).toNNReal
      IsCadlag (Y w.1) ∧ IsCadlag (fun t => Y w.1 t+J w.2 t) ∧
      Y w.1 0+J w.2 0=0 ∧ 0 < T w.2 ∧ L w.2=J w.2 s ∧ 0 < L w.2 ∧
      (∀ t < s,J w.2 t=0) ∧
      (∀ t l : ℝ, 0 < t →
        Tendsto (fun u : ℝ => if u < 0 then 0 else Y w.1 u.toNNReal) (𝓝[<] t) (𝓝 l) →
          Y w.1 t.toNNReal ≤ l) ∧
      Tendsto (fun u : ℝ => if u < 0 then 0 else Y w.1 u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y w.1 s)) := by
  have hC := Noba2021.Bridges.independentFirstMarkAtCoreContinuity P ρ Y hYm hY.cadlag_ae
  have hAt := Noba2021.Bridges.independentMarkTimeAETransfer P R ρ μ T L hTm hLm hLaw _ hC
  have hN' : ∀ᵐ w ∂P, ∀ t,N.X t w=Y w t := by
    exact hN
  have hNo : ∀ᵐ w ∂P, ∀ t l : ℝ, 0 < t →
      Tendsto (fun u : ℝ => if u < 0 then 0 else Y w u.toNNReal) (𝓝[<] t) (𝓝 l) →
        Y w t.toNNReal ≤ l := by
    filter_upwards [hN'] with w hw
    intro t l ht h
    rw [← hw t.toNNReal]
    apply Noba2021.Bridges.classicalCoreNoPositiveJumpsReal N w t l ht
    have H : (fun u : ℝ => if u < 0 then 0 else N.X u.toNNReal w) =
        (fun u : ℝ => if u < 0 then 0 else Y w u.toNNReal) := by
      funext u
      rw [hw]
    rwa [H]
  have hYP : ∀ᵐ w : Ω×Ξ ∂P.prod R, IsCadlag (Y w.1) := Measure.quasiMeasurePreserving_fst.ae hY.cadlag_ae
  have hJP : ∀ᵐ w : Ω×Ξ ∂P.prod R, IsCadlag (J w.2) := Measure.quasiMeasurePreserving_snd.ae hJ.cadlag_ae
  have hM' := Measure.quasiMeasurePreserving_snd (μ:=P) (ν:=R) |>.ae hM
  have hNP := Measure.quasiMeasurePreserving_fst (μ:=P) (ν:=R) |>.ae hNo
  filter_upwards [hYP,hJP,hM',hNP,hAt] with w hy hj hM hNo ht
  rcases hM with ⟨hpos,hMark,hl,hBefore⟩
  have hZ : IsCadlag (fun t => Y w.1 t+J w.2 t) := by
    intro t
    obtain ⟨y,hyl⟩ := (hy t).2
    obtain ⟨j,hjl⟩ := (hj t).2
    exact ⟨(hy t).1.add (hj t).1,y+j,hyl.add hjl⟩
  have hAt' := ht hpos
  have hc : ((T w.2).toNNReal:ℝ)=T w.2 := Real.coe_toNNReal _ hpos.le
  refine ⟨hy,hZ,?_,hpos,hMark,hl,hBefore,hNo,?_⟩
  · have hy0 := congrFun hY.start_zero w.1
    have hj0 := congrFun hJ.start_zero w.2
    change Y w.1 0=0 at hy0
    change J w.2 0=0 at hj0
    rw [hy0,hj0,add_zero]
  · simpa only [hc] using hAt'
