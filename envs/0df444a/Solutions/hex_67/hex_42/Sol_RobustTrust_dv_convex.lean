-- Prove2me | solution 1 for RobustTrust.dv_convex
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:42:56.768619+00:00
-- url     : https://prove2.me/submissions/a61e1340-dc12-4b28-8a62-f980edd40f27

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

open RobustTrust

private theorem probBound {T : Type} [MeasurableSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ] (f : T → ℝ) {C : ℝ} (h : ∀ t, |f t| ≤ C) :
    |∫ t, f t ∂μ| ≤ C := by
  have h' : ∀ᵐ t ∂μ, ‖f t‖ ≤ C := Filter.Eventually.of_forall fun t => by simpa using h t
  simpa using norm_integral_le_of_norm_le_const h'

private theorem uniformBound {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) :
    ∃ C : ℝ, ∀ (s : Belief Ω) (p : PrivStrat D), |privPayoff D p s| ≤ C := by
  let F (ω : Ω) := ∫ θ, ⨆ a, |D.u a ω θ| ∂(D.f ω)
  obtain ⟨C, hc⟩ := (Set.finite_range F).bddAbove
  refine ⟨C, fun s p => ?_⟩
  haveI : IsMarkovKernel p.1 := p.2
  have hp (ω : Ω) : |payoffProfile D p ω| ≤ C := by
    apply le_trans _ (hc (Set.mem_range_self ω))
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hD.2.2.2.2 ω)
    apply Filter.Eventually.of_forall
    intro θ
    rw [Real.norm_eq_abs]
    apply probBound
    intro a
    exact le_ciSup (isCompact_range (hD.2.2.2.1 ω θ).abs).bddAbove a
  unfold privPayoff dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ ω, s.1 ω * C := by
      apply Finset.sum_le_sum
      intro ω _
      rw [abs_mul, abs_of_nonneg (s.2.1 ω)]
      exact mul_le_mul_of_nonneg_left (hp ω) (s.2.1 ω)
    _ = C := by rw [← Finset.sum_mul, s.2.2, one_mul]

private theorem affineInf {ι : Type} [Nonempty ι] (a b : ℝ) (hb : 0 ≤ b)
    (v : ι → ℝ) (hv : BddBelow (range v)) :
    (⨅ i, a + b * v i) = a + b * ⨅ i, v i := by
  rcases hb.eq_or_lt with h|h
  · subst b; simp
  have hl (i) := add_le_add_right (mul_le_mul_of_nonneg_left (ciInf_le hv i) hb) a
  have hb' : BddBelow (range (fun i => a + b * v i)) := by
    refine ⟨a + b * (⨅ i, v i), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_left (ciInf_le hv i) hb) a
  apply le_antisymm
  · have h' : ((⨅ i, a + b * v i) - a) / b ≤ ⨅ i, v i := by
      refine le_ciInf fun i => (div_le_iff₀ h).mpr ?_
      linarith only [ciInf_le hb' i]
    linarith only [(div_le_iff₀ h).mp h']
  · exact le_ciInf hl

theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) (hτ : IsAdviserInfo μ₀ τ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun α => valueOfAdvice D τ μ₀ α) ∧
      ∀ α₁ ∈ Icc (0 : ℝ) 1, ∀ α₂ ∈ Icc (0 : ℝ) 1, α₁ < α₂ → 0 < valueOfAdvice D τ μ₀ α₁ →
        valueOfAdvice D τ μ₀ α₁ < valueOfAdvice D τ μ₀ α₂ := by
  haveI := hτ.1
  haveI := hD.1
  haveI : Nonempty (Belief Ω) := ⟨μ₀⟩
  haveI : Nonempty (ReportStrat Ω) := by unfold ReportStrat; infer_instance
  haveI : Nonempty (AgentStrat D) := by unfold AgentStrat; infer_instance
  obtain ⟨C, hc⟩ := uniformBound D hD
  let A (σ : AgentStrat D) := ∫ s, dot s.1 (stratProfile D σ s) ∂τ
  let B (σ : AgentStrat D) (β : ReportStrat Ω) :=
    ∫ s, ∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s) ∂τ
  have ha (σ) : A σ ≤ C := (le_abs_self _).trans (probBound τ _ (fun s => hc s (privAt D σ s)))
  have hb (σ β) : |B σ β| ≤ C := by
    haveI : IsMarkovKernel β.1 := β.2
    exact probBound τ _ (fun s => probBound (β.1 s) _ (fun m => hc s (privAt D σ m)))
  have hbdd (σ) : BddBelow (range (B σ)) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨β, rfl⟩
    exact (abs_le.mp (hb σ β)).1
  let L (σ : AgentStrat D) := ⨅ β, B σ β
  have hw (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (σ) :
      worstCase D τ x σ = x * A σ + (1-x) * L σ :=
    affineInf _ _ (sub_nonneg.mpr hx.2) (B σ) (hbdd σ)
  let β₀ : ReportStrat Ω := ⟨Kernel.const _ (Measure.dirac μ₀), by infer_instance⟩
  have hopt (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (σ) :
      worstCase D τ x σ ≤ optValue D τ x := by
    apply le_ciSup _ σ
    refine ⟨C, ?_⟩
    rintro _ ⟨σ', rfl⟩
    rw [hw x hx]
    have hL : L σ' ≤ C := (ciInf_le (hbdd σ') β₀).trans (abs_le.mp (hb σ' β₀)).2
    linarith only [mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hx.2),
      mul_le_mul_of_nonneg_left (ha σ') hx.1]
  have hcV : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun α => valueOfAdvice D τ μ₀ α) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha' hb' hab
    have hab' : a * x + b * y ∈ Icc (0 : ℝ) 1 := convex_Icc _ _ hx hy ha' hb' hab
    simp only [smul_eq_mul, valueOfAdvice]
    apply sub_le_iff_le_add.mpr
    apply ciSup_le
    intro σ
    have h1 := hopt x hx σ
    have h2 := hopt y hy σ
    rw [hw x hx] at h1
    rw [hw y hy] at h2
    rw [hw _ hab']
    linarith only [mul_le_mul_of_nonneg_left h1 ha', mul_le_mul_of_nonneg_left h2 hb',
      congrArg (fun r => r * L σ) hab, congrArg (fun r => r * noAdviceValue D μ₀) hab]
  refine ⟨hcV, ?_⟩
  have h₀ : valueOfAdvice D τ μ₀ 0 ≤ 0 := by
    apply sub_nonpos.mpr
    apply ciSup_le
    intro σ
    rw [hw 0 (by simp), zero_mul, zero_add, sub_zero, one_mul]
    apply (ciInf_le (hbdd σ) β₀).trans
    have ie (ω : Ω) : Integrable (fun s : Belief Ω => s.1 ω) τ := by
      have cont : Continuous (fun s : Belief Ω => s.1 ω) := (continuous_apply ω).comp continuous_subtype_val
      exact cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he : B σ β₀ = privPayoff D (privAt D σ μ₀) μ₀ := by
      simp only [B, β₀, Kernel.const_apply, integral_dirac, dot]
      rw [integral_finsetSum _ (fun ω _ => (ie ω).mul_const (stratProfile D σ μ₀ ω))]
      simp only [integral_mul_const, hτ.2.2]
      rfl
    rw [he]
    refine le_ciSup (f := fun p => privPayoff D p μ₀) ?_ (privAt D σ μ₀)
    refine ⟨C, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (abs_le.mp (hc μ₀ p)).2
  intro x hx y hy hxy hxpos
  have hypos := hx.1.trans_lt hxy
  have hp : 0 ≤ x / y := div_nonneg hx.1 hypos.le
  have hq : 0 < 1 - x / y := sub_pos.mpr ((div_lt_one hypos).mpr hxy)
  have h := hcV.2 hy (show (0 : ℝ) ∈ Icc 0 1 by simp) hp hq.le (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hypos.ne'] at h
  by_contra! hn
  linarith only [h, mul_le_mul_of_nonneg_left hn hp, mul_nonpos_of_nonneg_of_nonpos hq.le h₀,
    mul_pos hq hxpos]
