-- Prove2me | solution 1 for RefractedLevy2010.Bridges.compactIndependentLevySumLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:36:17.81265+00:00
-- url     : https://prove2.me/submissions/01a8474a-56e9-4e04-85bd-4e6c028bf1fe

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_44.hex_65.Thm_RefractedLevy2010_Bridges_levyIndependentSumAffine
import Theorems.hex_a4.hex_c5.Thm_RefractedLevy2010_Bridges_compactUniformLevyLimit
import Theorems.hex_1e.hex_7b.Thm_RefractedLevy2010_Bridges_uniformLimitNoPositiveJumps
import Theorems.hex_24.hex_74.Thm_RefractedLevy2010_Bridges_antitoneAfterDriftNoPositiveJump

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : ℕ → ℝ≥0 → Ω → ℝ) (F₀ : ℝ≥0 → Ω → ℝ)
    (G : ℕ → ℝ≥0 → Ω' → ℝ) (G₀ : ℝ≥0 → Ω' → ℝ)
    (hF : ∀ n,IsLevyProcess (F n) P) (hG : ∀ n,IsLevyProcess (G n) Q)
    (hmF : ∀ n t,Measurable (F n t)) (hmG : ∀ n t,Measurable (G n t))
    (hmF₀ : ∀ t,Measurable (F₀ t)) (hmG₀ : ∀ t,Measurable (G₀ t))
    (hF₀ : F₀ 0=(fun _ => 0)) (hG₀ : G₀ 0=(fun _ => 0))
    (hUF : ∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t=>F n t ω) (fun t=>F₀ t ω) atTop (Iic T))
    (hUG : ∀ᵐ ω ∂Q,∀ T,TendstoUniformlyOn (fun n t=>G n t ω) (fun t=>G₀ t ω) atTop (Iic T))
    (a b : ℕ → ℝ)
    (hFa : ∀ᵐ ω ∂P,∀ n,Antitone (fun t => F n t ω-a n*(t:ℝ)))
    (hGa : ∀ᵐ ω ∂Q,∀ n,Antitone (fun t => G n t ω-b n*(t:ℝ))) :
    let Z (n : ℕ) (t : ℝ≥0) (ω : Ω × Ω') := F n t ω.1+G n t ω.2
    let Z₀ (t : ℝ≥0) (ω : Ω × Ω') := F₀ t ω.1+G₀ t ω.2
    (∀ n,IsLevyProcess (Z n) (P.prod Q)) ∧ IsLevyProcess Z₀ (P.prod Q) ∧
    (∀ n t,Measurable (Z n t)) ∧ (∀ t,Measurable (Z₀ t)) ∧
    (∀ᵐ ω ∂P.prod Q,∀ T,TendstoUniformlyOn (fun n t=>Z n t ω) (fun t=>Z₀ t ω) atTop (Iic T)) ∧
    (∀ᵐ ω ∂P.prod Q,∀ n t l,0<t → Tendsto (fun s => Z n s ω) (𝓝[<] t) (𝓝 l) → Z n t ω ≤ l) ∧
    (∀ᵐ ω ∂P.prod Q,∀ t l,0<t → Tendsto (fun s => Z₀ s ω) (𝓝[<] t) (𝓝 l) → Z₀ t ω ≤ l) := by
  intro Z Z₀
  have hZ (n : ℕ) : IsLevyProcess (Z n) (P.prod Q) := by
    simpa only [one_mul,zero_mul,add_zero] using
      RefractedLevy2010.Bridges.levyIndependentSumAffine P Q (F n) (G n) (hF n) (hG n) (hmF n) (hmG n) 1 1 0
  have hZm (n : ℕ) (t : ℝ≥0) : Measurable (Z n t) :=
    ((hmF n t).comp measurable_fst).add ((hmG n t).comp measurable_snd)
  have hZ₀m (t : ℝ≥0) : Measurable (Z₀ t) :=
    ((hmF₀ t).comp measurable_fst).add ((hmG₀ t).comp measurable_snd)
  have hZ0 : Z₀ 0=(fun _ => 0) := by funext ω; simp [Z₀,hF₀,hG₀]
  have hZconv : ∀ᵐ ω ∂P.prod Q,∀ T,TendstoUniformlyOn (fun n t=>Z n t ω) (fun t=>Z₀ t ω) atTop (Iic T) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).ae hUF,
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae hUG] with ω hx hy T
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro e he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hx T) (e/2) (by positivity),
      Metric.tendstoUniformlyOn_iff.mp (hy T) (e/2) (by positivity)] with n hn hm t ht
    have h₁ := hn t ht
    have h₂ := hm t ht
    simp only [Real.dist_eq] at h₁ h₂ ⊢
    rw [abs_sub_comm] at h₁ h₂ ⊢
    change |Z n t ω-Z₀ t ω| < e
    rw [show Z n t ω-Z₀ t ω=(F n t ω.1-F₀ t ω.1)+(G n t ω.2-G₀ t ω.2) from by dsimp [Z,Z₀]; ring]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hNeg : ∀ᵐ ω ∂P.prod Q,∀ n t l,0<t →
      Tendsto (fun s => Z n s ω) (𝓝[<] t) (𝓝 l) → Z n t ω ≤ l := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).ae hFa,
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae hGa] with ω hf hg n
    apply RefractedLevy2010.Bridges.antitoneAfterDriftNoPositiveJump (fun t => Z n t ω) (a n+b n)
    intro s t hst
    dsimp only [Z]
    linarith only [hf n hst,hg n hst]
  refine ⟨hZ,RefractedLevy2010.Bridges.compactUniformLevyLimit (P.prod Q) Z Z₀ hZ
    (fun n t => (hZm n t).aemeasurable) (fun t => (hZ₀m t).aemeasurable) hZ0 hZconv,
    hZm,hZ₀m,hZconv,hNeg,?_⟩
  have hC : ∀ᵐ ω ∂P.prod Q,∀ n,IsCadlag (fun t => Z n t ω) :=
    ae_all_iff.mpr fun n => (hZ n).cadlag_ae
  filter_upwards [hC,hNeg,hZconv] with ω hc hn hu
  exact RefractedLevy2010.Bridges.uniformLimitNoPositiveJumps
    (fun n t => Z n t ω) (fun t => Z₀ t ω) hn (fun n t _ => (hc n t).2) hu
