-- Prove2me | solution 1 for ExplainInfoDesign.pooling_improvement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:43:07.070797+00:00
-- url     : https://prove2.me/submissions/cdda7332-7d57-4736-a87b-7aa4530693ec

import Mathlib
import Theorems.hex_c3.hex_51.Thm_ExplainInfoDesign_moments_isCompact
import Theorems.hex_43.hex_f0.Thm_ExplainInfoDesign_extreme_moments_pooling
open MeasureTheory Set ExplainInfoDesign

namespace GLHelp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]

lemma sig_le_one {K : ℕ} (π : Scheme E K) (s : Fin K) (θ : E) : π.sig s θ ≤ 1 := by
  have h := π.sum_sig θ
  rw [← h]
  exact Finset.single_le_sum (f := fun i => π.sig i θ) (fun i _ => π.sig_nonneg i θ)
    (Finset.mem_univ s)

lemma sig_integrable {K : ℕ} (F : Measure E) [IsFiniteMeasure F] (π : Scheme E K) (s : Fin K) :
    Integrable (π.sig s) F := by
  refine (integrable_const (1 : ℝ)).mono' (π.measurable_sig s).aestronglyMeasurable
    (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [π.sig_nonneg s θ], sig_le_one π s θ⟩

lemma sigProb_nonneg {K : ℕ} (F : Measure E) (π : Scheme E K) (s : Fin K) :
    0 ≤ sigProb F π s := integral_nonneg (π.sig_nonneg s)

lemma sum_sigProb {K : ℕ} (F : Measure E) [IsProbabilityMeasure F] (π : Scheme E K) :
    ∑ s, sigProb F π s = 1 := by
  unfold sigProb
  rw [← integral_finsetSum _ (fun s _ => sig_integrable F π s)]
  simp [π.sum_sig]

lemma postMean_mem [FiniteDimensional ℝ E] {K : ℕ} (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ)
    (F : Measure E) [IsFiniteMeasure F] (hF : F Θᶜ = 0) (π : Scheme E K) (s : Fin K)
    (hp : 0 < sigProb F π s) : postMean F π s ∈ Θ := by
  set f : E → NNReal := fun θ => Real.toNNReal (π.sig s θ) with hf
  have hfm : Measurable f := (π.measurable_sig s).real_toNNReal
  set μ : Measure E := F.withDensity (fun θ => (f θ : ENNReal)) with hμ
  have hμfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (sig_integrable F π s).hasFiniteIntegral
  have hint : ∫ θ, θ ∂μ = ∫ θ, π.sig s θ • θ ∂F := by
    rw [hμ, integral_withDensity_eq_integral_smul hfm]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [hf, NNReal.smul_def, Real.coe_toNNReal _ (π.sig_nonneg s θ)]
  have hmass : (μ univ).toReal = sigProb F π s := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold sigProb
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (π.sig_nonneg s))
      (π.measurable_sig s).aestronglyMeasurable]
    congr 1
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0] at hmass
    simp at hmass
    linarith
  have hae : ∀ᵐ θ ∂μ, θ ∈ Θ := by
    rw [hμ, ae_withDensity_iff (by fun_prop)]
    have : ∀ᵐ θ ∂F, θ ∈ Θ := by
      rw [ae_iff]; exact hF
    filter_upwards [this] with θ h _ using h
  have hbdd : ∃ C, ∀ θ ∈ Θ, ‖θ‖ ≤ C := hΘk.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hbdd
  have hiμ : Integrable (fun θ : E => θ) μ := by
    refine Integrable.of_bound (C := C) aestronglyMeasurable_id ?_
    filter_upwards [hae] with θ h using hC θ h
  haveI : NeZero μ := ⟨hμ0⟩
  have := Convex.average_mem hΘc hΘk.isClosed hae hiμ
  rw [average_eq, hint, measureReal_def, hmass] at this
  exact this

lemma expUtil_mem_Icc [FiniteDimensional ℝ E] {K : ℕ} (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ)
    (F : Measure E) (hP : IsPrior Θ F) (u : E → ℝ) (hu : ∀ x ∈ Θ, u x ∈ Icc (0 : ℝ) 1)
    (π : Scheme E K) : expUtil F u π ∈ Icc (0 : ℝ) 1 := by
  haveI := hP.isProbability
  have hterm : ∀ s, 0 ≤ sigProb F π s * u (postMean F π s) ∧
      sigProb F π s * u (postMean F π s) ≤ sigProb F π s := by
    intro s
    rcases (sigProb_nonneg F π s).eq_or_lt with h | h
    · rw [← h]; simp
    · have hm := hu _ (postMean_mem Θ hΘc hΘk F hP.null_compl π s h)
      exact ⟨mul_nonneg h.le hm.1, by nlinarith [hm.2]⟩
  constructor
  · exact Finset.sum_nonneg fun s _ => (hterm s).1
  · calc expUtil F u π ≤ ∑ s, sigProb F π s := Finset.sum_le_sum fun s _ => (hterm s).2
      _ = 1 := sum_sigProb F π

def constScheme (K : ℕ) (hK : 1 ≤ K) : Scheme E K where
  sig s _ := if s = ⟨0, hK⟩ then 1 else 0
  measurable_sig s := measurable_const
  sig_nonneg s θ := by split_ifs <;> norm_num
  sum_sig θ := by simp

/-- Utility comparison used after `pooling_improvement`. -/
lemma expUtil_le_of_improve {K : ℕ} (F : Measure E) (u : E → ℝ) (π π' : Scheme E K)
    (hmean : ∀ s, 0 < sigProb F π' s → postMean F π' s = postMean F π s)
    (hw : ∑ s, u (postMean F π s) * sigProb F π s ≤ ∑ s, u (postMean F π s) * sigProb F π' s) :
    expUtil F u π ≤ expUtil F u π' := by
  unfold expUtil
  calc ∑ s, sigProb F π s * u (postMean F π s) = ∑ s, u (postMean F π s) * sigProb F π s := by
        simp [mul_comm]
    _ ≤ ∑ s, u (postMean F π s) * sigProb F π' s := hw
    _ = ∑ s, sigProb F π' s * u (postMean F π' s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rcases (sigProb_nonneg F π' s).eq_or_lt with h | h
        · rw [← h]; simp
        · rw [hmean s h, mul_comm]

end GLHelp

open GLHelp in
lemma mom_mem_L {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    {K : ℕ} (F : Measure E) [IsFiniteMeasure F] (π : Scheme E K) (s : Fin K) :
    ∫ θ, π.sig s θ • θ ∂F = sigProb F π s • postMean F π s := by
  rcases (sigProb_nonneg F π s).eq_or_lt with h | h
  · rw [← h, zero_smul]
    have h0 : π.sig s =ᵐ[F] 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun θ => π.sig_nonneg s θ)
        (sig_integrable F π s)).1 h.symm
      exact this
    rw [integral_congr_ae (g := fun _ => (0 : E))]
    · simp
    · filter_upwards [h0] with θ hθ
      simp [hθ]
  · unfold postMean
    rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ) (F : Measure E) [IsFiniteMeasure F]
    (hF : F Θᶜ = 0) (hFac : F ≪ volume) {K : ℕ} (π : Scheme E K) (w : Fin K → ℝ) :
    ∃ π' : Scheme E K, IsPooling (Module.finrank ℝ E + 1) Θ F π' ∧
      (∀ s, 0 < sigProb F π' s → postMean F π' s = postMean F π s) ∧
      ∑ s, w s * sigProb F π s ≤ ∑ s, w s * sigProb F π' s := by
  classical
  set M : Scheme E K → (Fin K → ℝ × E) :=
    fun π => fun s => (sigProb F π s, ∫ θ, π.sig s θ • θ ∂F) with hM
  set μ : Fin K → E := fun s => postMean F π s with hμ
  set L : Set (Fin K → ℝ × E) := {y | ∀ s, (y s).2 = (y s).1 • μ s} with hL
  have hLc : IsClosed L := by
    simp only [hL, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_eq (by fun_prop) (by fun_prop)
  set Φ := Set.range M ∩ L with hΦ
  have hΦc : IsCompact Φ := (moments_isCompact Θ hΘk F hF K).inter_right hLc
  have hπΦ : M π ∈ Φ := ⟨⟨π, rfl⟩, fun s => mom_mem_L F π s⟩
  set f : (Fin K → ℝ × E) → ℝ := fun y => ∑ s, w s * (y s).1 with hfdef
  have hfc : Continuous f := by fun_prop
  obtain ⟨x0, hx0Φ, hx0max⟩ := hΦc.exists_isMaxOn ⟨_, hπΦ⟩ hfc.continuousOn
  set A := {y | y ∈ Φ ∧ ∀ z ∈ Φ, f z ≤ f y} with hA
  have hAcl : IsClosed {y : Fin K → ℝ × E | ∀ z ∈ Φ, f z ≤ f y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le continuous_const hfc
  have hAc : IsCompact A := hΦc.inter_right hAcl
  have hAne : A.Nonempty := ⟨x0, hx0Φ, fun z hz => hx0max hz⟩
  obtain ⟨x, hxA⟩ := hAc.extremePoints_nonempty hAne
  have hext : IsExtreme ℝ Φ A := by
    refine ⟨fun y hy => hy.1, ?_⟩
    intro x₁ hx₁ x₂ hx₂ y hy hseg
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have h1 := hy.2 x₁ hx₁
    have h2 := hy.2 x₂ hx₂
    have hlin : f (a • x₁ + b • x₂) = a * f x₁ + b * f x₂ := by
      simp only [hfdef, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hlin] at h1 h2
    have ha' : a = 1 - b := by linarith
    have e2 : f x₁ ≤ f x₂ := by
      have h3 : b * f x₁ ≤ b * f x₂ := by rw [ha'] at h1; nlinarith
      exact le_of_mul_le_mul_left h3 hb
    have e1 : f x₂ ≤ f x₁ := by
      have h3 : a * f x₂ ≤ a * f x₁ := by
        have hb' : b = 1 - a := by linarith
        rw [hb'] at h2; nlinarith
      exact le_of_mul_le_mul_left h3 ha
    have heq : f x₁ = f x₂ := le_antisymm e2 e1
    have hval : a * f x₁ + b * f x₂ = f x₁ := by rw [← heq, ← add_mul, hab, one_mul]
    refine And.intro hx₁ (fun z hz => ?_)
    have := hy.2 z hz; rw [hlin, hval] at this; exact this
  have hxΦ : x ∈ Set.extremePoints ℝ Φ := hext.extremePoints_subset_extremePoints hxA
  obtain ⟨π', hπ'M, hpool⟩ := extreme_moments_pooling Θ hΘc hΘk F hF hFac K μ x hxΦ
  have hxL : x ∈ L := (hxA.1.1).2
  refine ⟨π', hpool, ?_, ?_⟩
  · intro s hs
    have h1 := hxL s
    rw [← hπ'M] at h1
    simp only at h1
    unfold postMean
    rw [h1, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rfl
  · have := hxA.1.2 (M π) hπΦ
    rw [← hπ'M] at this
    simpa [hfdef, hM] using this
