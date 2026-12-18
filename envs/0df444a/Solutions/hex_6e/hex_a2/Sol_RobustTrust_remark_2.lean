-- Prove2me | solution 1 for RobustTrust.remark_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:30:25.917858+00:00
-- url     : https://prove2.me/submissions/4bb877bb-54d5-4e59-b32a-d75229b13b67

import Mathlib
import Definitions.hex_fd.hex_1c.Def_RobustTrust_Model
open MeasureTheory ProbabilityTheory Set
namespace RobustTrust
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Ω : Type} [Fintype Ω]

lemma u_integrable (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (θ : D.Θ)
    (ν : Measure D.A) [IsFiniteMeasure ν] : Integrable (fun a => D.u a ω θ) ν :=
  (hD.2.2.2.1 ω θ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma u_bdd (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (θ : D.Θ) :
    BddAbove (range fun a => |D.u a ω θ|) :=
  (isCompact_range (continuous_abs.comp (hD.2.2.2.1 ω θ))).bddAbove

lemma abs_u_le (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (θ : D.Θ) (a : D.A) :
    |D.u a ω θ| ≤ ⨆ a, |D.u a ω θ| := le_ciSup (u_bdd D hD ω θ) a

lemma inner_sm (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (κ : Kernel D.Θ D.A)
    [IsSFiniteKernel κ] :
    StronglyMeasurable (fun θ => ∫ a, D.u a ω θ ∂(κ θ)) := by
  apply StronglyMeasurable.integral_kernel_prod_right (f := fun θ a => D.u a ω θ)
  apply Measurable.stronglyMeasurable
  exact (hD.2.2.1 ω).comp measurable_swap

lemma inner_bound (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (ν : Measure D.A)
    [IsProbabilityMeasure ν] (θ : D.Θ) : ‖∫ a, D.u a ω θ ∂ν‖ ≤ ⨆ a, |D.u a ω θ| := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun a => D.u a ω θ)
    (C := ⨆ a, |D.u a ω θ|) (Filter.Eventually.of_forall fun a => abs_u_le D hD ω θ a)
  simpa using this

lemma inner_integrable (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (κ : Kernel D.Θ D.A)
    [IsMarkovKernel κ] : Integrable (fun θ => ∫ a, D.u a ω θ ∂(κ θ)) (D.f ω) := by
  refine Integrable.mono' (hD.2.2.2.2 ω) (inner_sm D hD ω κ).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun θ => inner_bound D hD ω (κ θ) θ

/-- mixture of two Markov kernels -/
noncomputable def mixKernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (t : ℝ)
    (κ η : Kernel X Y) : Kernel X Y where
  toFun x := ENNReal.ofReal t • κ x + ENNReal.ofReal (1 - t) • η x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((Kernel.measurable_coe κ hs).const_mul _).add ((Kernel.measurable_coe η hs).const_mul _)

lemma mixKernel_apply {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (t : ℝ)
    (κ η : Kernel X Y) (x : X) :
    mixKernel t κ η x = ENNReal.ofReal t • κ x + ENNReal.ofReal (1 - t) • η x := rfl

lemma mixKernel_markov {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsMarkovKernel (mixKernel t κ η) := by
  constructor
  intro x
  constructor
  simp only [mixKernel_apply, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ht0 (by linarith)]
  simp

lemma payoffProfile_mix (D : DecisionProblem Ω) (hD : D.IsAdmissible) (σ₁ σ₂ : PrivStrat D)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    payoffProfile D ⟨mixKernel t σ₁.1 σ₂.1, by
      haveI := σ₁.2; haveI := σ₂.2; exact mixKernel_markov t ht0 ht1 _ _⟩ =
      t • payoffProfile D σ₁ + (1 - t) • payoffProfile D σ₂ := by
  haveI := σ₁.2; haveI := σ₂.2
  funext ω
  simp only [payoffProfile, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ θ, ∫ a, D.u a ω θ ∂(mixKernel t σ₁.1 σ₂.1 θ) =
      t * ∫ a, D.u a ω θ ∂(σ₁.1 θ) + (1 - t) * ∫ a, D.u a ω θ ∂(σ₂.1 θ) := by
    intro θ
    rw [mixKernel_apply, integral_add_measure, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (by linarith)]
    · simp [smul_eq_mul]
    · exact (u_integrable D hD ω θ (σ₁.1 θ)).smul_measure ENNReal.ofReal_ne_top
    · exact (u_integrable D hD ω θ (σ₂.1 θ)).smul_measure ENNReal.ofReal_ne_top
  simp_rw [h1]
  rw [integral_add, integral_const_mul, integral_const_mul]
  · exact (inner_integrable D hD ω σ₁.1).const_mul _
  · exact (inner_integrable D hD ω σ₂.1).const_mul _

lemma feasible_convex (D : DecisionProblem Ω) (hD : D.IsAdmissible) :
    Convex ℝ (feasibleProfiles D) := by
  rintro _ ⟨σ₁, rfl⟩ _ ⟨σ₂, rfl⟩ a b ha hb hab
  refine ⟨⟨mixKernel a σ₁.1 σ₂.1, by
      haveI := σ₁.2; haveI := σ₂.2; exact mixKernel_markov a ha (by linarith) _ _⟩, ?_⟩
  rw [payoffProfile_mix D hD σ₁ σ₂ a ha (by linarith)]
  rw [show (1 - a) = b by linarith]


lemma dot_lt_of_lt (μ : Belief Ω) (w v : Ω → ℝ) (h : ∀ ω, w ω < v ω) : dot μ.1 w < dot μ.1 v := by
  have hsum : ∑ ω, μ.1 ω = 1 := μ.2.2
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < μ.1 ω := by
    by_contra hc
    push Not at hc
    have : ∑ ω, μ.1 ω ≤ 0 := Finset.sum_nonpos fun ω _ => hc ω
    linarith
  unfold dot
  apply Finset.sum_lt_sum
  · intro ω _; exact mul_le_mul_of_nonneg_left (h ω).le (μ.2.1 ω)
  · exact ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (h ω₀) hω₀⟩

theorem remark_2' (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    (w : Ω → ℝ) (hw : w ∈ feasibleProfiles D) :
    (∃ (σ : PrivStrat D) (μ : Belief Ω), payoffProfile D σ = w ∧ IsBayesOptimal D μ σ) ↔
      ¬ ∃ v ∈ feasibleProfiles D, ∀ ω, w ω < v ω := by
  constructor
  · rintro ⟨σ, μ, rfl, hbo⟩ ⟨v, ⟨σ', rfl⟩, hlt⟩
    have := hbo σ'
    unfold privPayoff at this
    linarith [dot_lt_of_lt μ _ _ hlt]
  · intro hnd
    classical
    have hne : Nonempty Ω := by
      by_contra hE
      rw [not_nonempty_iff] at hE
      exact hnd ⟨w, hw, fun ω => isEmptyElim ω⟩
    obtain ⟨σ, rfl⟩ := hw
    set w := payoffProfile D σ
    let s : Set (Ω → ℝ) := {v | ∀ ω, w ω < v ω}
    have hs_conv : Convex ℝ s := by
      intro x hx y hy a b ha hb hab ω
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have e : a * x ω + b * y ω - w ω = a * (x ω - w ω) + b * (y ω - w ω) := by
        have : w ω = (a + b) * w ω := by rw [hab, one_mul]
        linarith [this]
      have h1 : 0 < x ω - w ω := by linarith [hx ω]
      have h2 : 0 < y ω - w ω := by linarith [hy ω]
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]
      · subst ha'
        have hb1 : b = 1 := by linarith
        subst hb1; nlinarith
    have hs_open : IsOpen s := by
      have : s = ⋂ ω, {v : Ω → ℝ | w ω < v ω} := by ext v; simp [s]
      rw [this]
      exact isOpen_iInter_of_finite fun ω => isOpen_lt continuous_const (continuous_apply ω)
    have hdisj : Disjoint s (feasibleProfiles D) := by
      rw [Set.disjoint_left]
      intro v hv hvW
      exact hnd ⟨v, hvW, hv⟩
    obtain ⟨f, u, hfs, hft⟩ := geometric_hahn_banach_open hs_conv hs_open (feasible_convex D hD) hdisj
    -- coefficients
    let c : Ω → ℝ := fun ω => f (Pi.single ω 1)
    have hf_eq : ∀ v : Ω → ℝ, f v = ∑ ω, c ω * v ω := by
      intro v
      conv_lhs => rw [show v = ∑ ω, v ω • Pi.single ω (1:ℝ) by
        ext x; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      simp [c, mul_comm]
    -- `w + ε • 1 + t • e_ω ∈ s`
    have hmem : ∀ (ε : ℝ), 0 < ε → ∀ (t : ℝ), 0 ≤ t → ∀ ω₀ : Ω,
        (w + fun _ => ε) + t • Pi.single ω₀ (1:ℝ) ∈ s := by
      intro ε hε t ht ω₀ ω
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : 0 ≤ t * (Pi.single ω₀ (1:ℝ) : Ω → ℝ) ω := by
        by_cases h : ω = ω₀
        · subst h; simp [ht]
        · simp [Pi.single_apply, h]
      linarith
    have hfw : f w ≤ u := by
      by_contra hc
      push Not at hc
      -- f (w + ε) → f w
      have hcont : Continuous fun ε : ℝ => f (w + fun _ => ε) := by
        simp_rw [hf_eq]; fun_prop
      have : ∀ᶠ ε in nhdsWithin (0:ℝ) (Ioi 0), u < f (w + fun _ => ε) := by
        have h0 : f (w + fun _ => (0:ℝ)) = f w := by
          rw [show (w + fun _ => (0:ℝ)) = w by ext; simp]
        have := (hcont.tendsto 0)
        rw [h0] at this
        exact (this.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hc)
      obtain ⟨ε, hε1, hε2⟩ := (this.and self_mem_nhdsWithin).exists
      have h3 := hmem ε hε2 0 le_rfl
      simp only [zero_smul, add_zero] at h3
      have := hfs _ (h3 (Classical.arbitrary Ω))
      linarith
    have hwW : w ∈ feasibleProfiles D := ⟨σ, rfl⟩
    have hfu : f w = u := le_antisymm hfw (hft w hwW)
    have hc_nonpos : ∀ ω, c ω ≤ 0 := by
      intro ω₀
      by_contra hc
      push Not at hc
      have hlin : ∀ t : ℝ, f ((w + fun _ => (1:ℝ)) + t • Pi.single ω₀ (1:ℝ)) =
          f (w + fun _ => (1:ℝ)) + t * c ω₀ := by
        intro t; rw [map_add, map_smul, smul_eq_mul]
      obtain ⟨t, ht⟩ := exists_gt ((u - f (w + fun _ => (1:ℝ))) / c ω₀)
      have htpos : 0 ≤ t := by
        have : 0 ≤ (u - f (w + fun _ => (1:ℝ))) / c ω₀ := by
          apply div_nonneg _ hc.le
          have := hfs _ (by simpa using hmem 1 one_pos 0 le_rfl ω₀)
          linarith
        linarith
      have h1 := hfs _ (hmem 1 one_pos t htpos ω₀)
      rw [hlin] at h1
      rw [div_lt_iff₀ hc] at ht
      linarith
    set S := ∑ ω, c ω with hS
    have hSneg : S < 0 := by
      rcases (Finset.sum_nonpos (fun ω (_ : ω ∈ Finset.univ) => hc_nonpos ω)).lt_or_eq with h | h
      · exact h
      · exfalso
        have hall : ∀ ω, c ω = 0 := by
          intro ω
          have := (Finset.sum_eq_zero_iff_of_nonpos (fun ω (_ : ω ∈ Finset.univ) => hc_nonpos ω)).1 h
          exact this ω (Finset.mem_univ _)
        have hf0 : ∀ v, f v = 0 := by intro v; rw [hf_eq]; simp [hall]
        have := hfs _ (by simpa using hmem 1 one_pos 0 le_rfl (Classical.arbitrary Ω))
        rw [hf0] at this
        have := hft w hwW
        rw [hf0] at this
        linarith
    let μv : Ω → ℝ := fun ω => c ω / S
    have hμ : μv ∈ stdSimplex ℝ Ω := by
      refine ⟨fun ω => div_nonneg_of_nonpos (hc_nonpos ω) hSneg.le, ?_⟩
      simp only [μv]
      rw [← Finset.sum_div, ← hS, div_self hSneg.ne]
    refine ⟨σ, ⟨μv, hμ⟩, rfl, ?_⟩
    intro σ'
    unfold privPayoff dot
    have key : f w ≤ f (payoffProfile D σ') := hfu ▸ hft _ ⟨σ', rfl⟩
    rw [hf_eq, hf_eq] at key
    simp only [μv, div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_le_div_of_nonpos_of_le hSneg.le key
end RobustTrust

open RobustTrust in
theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    (w : Ω → ℝ) (hw : w ∈ feasibleProfiles D) :
    (∃ (σ : PrivStrat D) (μ : Belief Ω), payoffProfile D σ = w ∧ IsBayesOptimal D μ σ) ↔
      ¬ ∃ v ∈ feasibleProfiles D, ∀ ω, w ω < v ω :=
  remark_2' D hD w hw
