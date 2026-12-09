-- Prove2me | solution 1 for Noba2021.Bridges.independentFirstMarkAtCoreContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:42:21.585985+00:00
-- url     : https://prove2.me/submissions/b099e073-7931-442c-9a04-5d15dc159634

import Theorems.hex_bb.hex_16.Thm_Noba2021_Bridges_independentDiffuseAvoidsCountablePathSet
import Theorems.hex_34.hex_91.Thm_Noba2021_Bridges_measurableCadlagLeftEvaluation
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_9b.hex_86.Thm_Noba2021_Bridges_cadlagCountableDiscontinuitiesReal
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ]
    (Y : Ω → ℝ≥0 → ℝ) (hY : Measurable Y) (hPath : ∀ᵐ ω ∂P, IsCadlag (Y ω)) :
    ∀ᵐ p ∂P.prod μ, 0<p.2 →
      Tendsto (fun u : ℝ => if u<0 then 0 else Y p.1 u.toNNReal)
        (𝓝[<] p.2) (𝓝 (Y p.1 p.2.toNNReal)) := by
  obtain ⟨E,hEm,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  obtain ⟨V,hVm,hV⟩ := Noba2021.Bridges.measurableCadlagLeftEvaluation
  let W (p : Ω×ℝ) := (Y p.1,Real.toNNReal p.2)
  have hW : Measurable W := (hY.comp measurable_fst).prodMk measurable_snd.real_toNNReal
  let B : Set (Ω×ℝ) := {p | 0<p.2 ∧ E (W p)≠V (W p)}
  have hBm : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_eq_fun (hEm.comp hW) (hVm.comp hW)).compl
  let R (ω : Ω) (s : ℝ) := if s<0 then 0 else Y ω s.toNNReal
  have H (ω : Ω) (ho : IsCadlag (Y ω)) (s : ℝ) (hs : 0<s) (l : ℝ)
      (hl : Tendsto (R ω) (𝓝[<] s) (𝓝 l)) : V (W (ω,s))=l := by
    have hT : Tendsto (fun t : ℝ≥0 => (t:ℝ)) (𝓝[<] s.toNNReal) (𝓝[<] s) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · have hh : Tendsto (fun t : ℝ≥0 => (t:ℝ)) (𝓝[<] s.toNNReal) (𝓝 (s.toNNReal:ℝ)) :=
          (NNReal.continuous_coe.continuousAt (x:=s.toNNReal)).tendsto.mono_left nhdsWithin_le_nhds
        simpa only [Real.coe_toNNReal _ hs.le] using hh
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have H' : (t:ℝ)<(s.toNNReal:ℝ) := by exact_mod_cast (show t<s.toNNReal from ht)
        simpa only [mem_Iio,Real.coe_toNNReal _ hs.le] using H'
    have h' : Tendsto (Y ω) (𝓝[<] s.toNNReal) (𝓝 l) := by
      simpa only [Function.comp_def,R,if_neg (NNReal.coe_nonneg _).not_gt,Real.toNNReal_coe] using hl.comp hT
    exact hV (Y ω) (fun t => (ho t).1) s.toNNReal (Real.toNNReal_pos.mpr hs) l h'
  have hCount : ∀ᵐ ω ∂P,(Prod.mk ω ⁻¹' B).Countable := by
    filter_upwards [hPath] with ω ho
    have hp := Noba2021.Bridges.initialAtomPathHyp (Y ω) ho 0 1 (by norm_num)
    have hRc : ∀ s, ContinuousWithinAt (R ω) (Ici s) s := by simpa [R] using hp.rc
    have hRl : ∀ s, ∃ l : ℝ,Tendsto (R ω) (𝓝[<] s) (𝓝 l) := by simpa [R] using hp.ll
    refine (Noba2021.Bridges.cadlagCountableDiscontinuitiesReal (R ω) hRc hRl).mono ?_
    intro s hs
    change 0<s ∧ E (W (ω,s))≠V (W (ω,s)) at hs
    intro hC
    have hL : Tendsto (R ω) (𝓝[<] s) (𝓝 (Y ω s.toNNReal)) := by
      simpa only [R,if_neg hs.1.not_gt] using hC.tendsto.mono_left nhdsWithin_le_nhds
    exact hs.2 ((hE _ (fun t => (ho t).1) _).trans (H ω ho s hs.1 _ hL).symm)
  have hNull := Noba2021.Bridges.independentDiffuseAvoidsCountablePathSet P μ B hBm hCount
  have hYae : ∀ᵐ p ∂P.prod μ, IsCadlag (Y p.1) :=
    Measure.quasiMeasurePreserving_fst.ae hPath
  have hB : ∀ᵐ p ∂P.prod μ,p∉B := ae_iff.mpr (by simpa only [Classical.not_not,Set.setOf_mem_eq] using hNull)
  filter_upwards [hYae,hB] with p hp hb
  intro hs
  obtain ⟨l,hl⟩ := (Noba2021.Bridges.initialAtomPathHyp (Y p.1) hp 0 1 (by norm_num)).ll p.2
  have hL : Tendsto (R p.1) (𝓝[<] p.2) (𝓝 l) := by simpa [R] using hl
  have he : E (W p)=V (W p) := by by_contra hb'; exact hb ⟨hs,hb'⟩
  have hVa := H p.1 hp p.2 hs l hL
  change V (W p)=l at hVa
  have hEa : E (W p)=Y p.1 p.2.toNNReal := hE _ (fun t => (hp t).1) _
  rwa [← hVa,← he,hEa] at hL
