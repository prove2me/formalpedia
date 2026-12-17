-- Prove2me | solution 1 for SwapSchur.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:09:43.198674+00:00
-- url     : https://prove2.me/submissions/9eb7ea0c-8402-43d9-b11e-c8b4d5fa40f8

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

/-- `1/(1-x) ≤ e^{2x}` on `[0, 1/2]`. -/
private lemma aux_one_div_one_sub_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 / (1 - x) ≤ Real.exp (2 * x) := by
  have h1 : 0 < 1 - x := by linarith
  rw [div_le_iff₀ h1]
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x); linarith
  nlinarith

/-- The closed form of the geometric moment generating function is at most `e^{2t/p}`
when `0 ≤ t ≤ p/2`. -/
private lemma aux_geom_sum_bound {p t : ℝ} (hp0 : 0 < p) (ht0 : 0 ≤ t) (htp : t ≤ p / 2) :
    p * Real.exp t / (1 - Real.exp t * (1 - p)) ≤ Real.exp (2 * t / p) := by
  have hEinv : 1 - t ≤ Real.exp (-t) := by have := Real.add_one_le_exp (-t); linarith
  have hexpneg : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hpt : 0 < p - t := by linarith
  have hden : p - t ≤ Real.exp (-t) - (1 - p) := by linarith
  have hden2 : 0 < Real.exp (-t) - (1 - p) := by linarith
  have key : p * Real.exp t / (1 - Real.exp t * (1 - p)) = p / (Real.exp (-t) - (1 - p)) := by
    have hden1 : 1 - Real.exp t * (1 - p) = Real.exp t * (Real.exp (-t) - (1 - p)) := by
      linear_combination -hexpneg
    rw [hden1, mul_comm p, mul_div_mul_left _ _ (Real.exp_pos t).ne']
  rw [key]
  calc p / (Real.exp (-t) - (1 - p)) ≤ p / (p - t) :=
        div_le_div_of_nonneg_left hp0.le hpt hden
    _ = 1 / (1 - t / p) := by field_simp
    _ ≤ Real.exp (2 * (t / p)) :=
        aux_one_div_one_sub_le_exp (div_nonneg ht0 hp0.le) (by rw [div_le_iff₀ hp0]; linarith)
    _ = Real.exp (2 * t / p) := by ring_nf

/-- Integrability of `e^{tX}` and the bound `E[e^{tX}] ≤ e^{2t/p}` for a geometric variable
`X` on `{1,2,…}` with parameter `p` and `0 ≤ t ≤ p/2`. -/
private lemma aux_geom_mgf_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℕ) (hX : Measurable X) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hgeom : ∀ n : ℕ, μ {ω | X ω = n} =
      if 1 ≤ n then ENNReal.ofReal ((1 - p) ^ (n - 1) * p) else 0)
    (t : ℝ) (ht0 : 0 ≤ t) (htp : t ≤ p / 2) :
    Integrable (fun ω => Real.exp (t * (X ω : ℝ))) μ ∧
      mgf (fun ω => (X ω : ℝ)) μ t ≤ Real.exp (2 * t / p) := by
  set r := Real.exp t * (1 - p) with hr
  have hr0 : 0 ≤ r := mul_nonneg (Real.exp_pos t).le (by linarith)
  have hr1 : r < 1 := by
    have h1 : 1 - p < Real.exp (-p) := by
      have := Real.add_one_lt_exp (show -p ≠ 0 by linarith); linarith
    have h2 : Real.exp (-p) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    calc r = Real.exp t * (1 - p) := rfl
      _ < Real.exp t * Real.exp (-t) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) (Real.exp_pos t)
      _ = 1 := h3
  set S : ℝ := p * Real.exp t / (1 - r) with hS
  set f : ℕ → ℝ := fun n => if 1 ≤ n then Real.exp (t * n) * ((1 - p) ^ (n - 1) * p) else 0
    with hf
  have hf_nonneg : ∀ n, 0 ≤ f n := by
    intro n
    simp only [hf]
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg (by linarith) _) hp0.le)
    · exact le_rfl
  have hf_sum : HasSum f S := by
    rw [← hasSum_nat_add_iff' 1]
    have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (p * Real.exp t)
    have hf0 : f 0 = 0 := by simp [hf]
    simp only [Finset.sum_range_one, hf0, sub_zero]
    have hfun : (fun n => f (n + 1)) = fun n => p * Real.exp t * r ^ n := by
      funext n
      simp only [hf, hr]
      rw [if_pos (by omega), Nat.add_sub_cancel]
      have : t * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * t := by ring
      rw [this, Real.exp_nat_mul, mul_pow]
      ring
    have hval : S = p * Real.exp t * (1 - r)⁻¹ := by rw [hS, div_eq_mul_inv]
    rw [hfun, hval]
    exact hg
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (X ω : ℝ))) ∂μ = ENNReal.ofReal S := by
    have hmeas : Measurable (fun n : ℕ => ENNReal.ofReal (Real.exp (t * (n : ℝ)))) :=
      measurable_from_nat
    rw [← lintegral_map hmeas hX, lintegral_countable']
    have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (t * (n : ℝ))) * (Measure.map X μ) {n} =
        ENNReal.ofReal (f n) := by
      intro n
      rw [Measure.map_apply hX (measurableSet_singleton n)]
      have hpre : X ⁻¹' {n} = {ω | X ω = n} := rfl
      rw [hpre, hgeom n]
      simp only [hf]
      split_ifs with h
      · rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      · simp
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_sum.summable, hf_sum.tsum_eq]
  have hmeasf : Measurable (fun ω => Real.exp (t * (X ω : ℝ))) := by
    have : Measurable (fun n : ℕ => Real.exp (t * (n : ℝ))) := measurable_from_nat
    exact this.comp hX
  have hnn : 0 ≤ᵐ[μ] (fun ω => Real.exp (t * (X ω : ℝ))) :=
    Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le)
  have hint : Integrable (fun ω => Real.exp (t * (X ω : ℝ))) μ := by
    refine ⟨hmeasf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hS_nonneg : 0 ≤ S := hf_sum.nonneg hf_nonneg
  have hmgf : mgf (fun ω => (X ω : ℝ)) μ t = S := by
    simp only [mgf]
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeasf.aestronglyMeasurable, hlint,
      ENNReal.toReal_ofReal hS_nonneg]
  rw [hmgf, hS, hr]
  exact aux_geom_sum_bound hp0 ht0 htp

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (Z : Fin k → Ω → ℕ) (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hgeom : ∀ i (t : ℕ), μ {ω | Z i ω = t} =
      if 1 ≤ t then ENNReal.ofReal ((1 - p i) ^ (t - 1) * p i) else 0)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ {ω | 2 * (∑ i, 1 / p i) +
        (2 / Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ p) * Real.log (1 / ε) <
          ∑ i, (Z i ω : ℝ)} ≤ ENNReal.ofReal ε := by
  set ps := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ p with hps
  have hps_le : ∀ i, ps ≤ p i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hps_pos : 0 < ps := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ p
    rw [hps, hi]; exact (hp i).1
  set t := ps / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have htp : ∀ i, t ≤ p i / 2 := fun i => by have := hps_le i; rw [ht]; linarith
  set Y : Fin k → Ω → ℝ := fun i ω => (Z i ω : ℝ) with hY
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    (measurable_from_nat (f := (Nat.cast : ℕ → ℝ))).comp (hZm i)
  have hYind : iIndepFun Y μ :=
    hind.comp (fun _ (n : ℕ) => (n : ℝ)) (fun _ => measurable_from_nat)
  have hbound : ∀ i, Integrable (fun ω => Real.exp (t * (Z i ω : ℝ))) μ ∧
      mgf (fun ω => (Z i ω : ℝ)) μ t ≤ Real.exp (2 * t / p i) := fun i =>
    aux_geom_mgf_bound μ (Z i) (hZm i) (p i) (hp i).1 (hp i).2 (hgeom i) t ht0 (htp i)
  set a := 2 * (∑ i, 1 / p i) + (2 / ps) * Real.log (1 / ε) with ha
  have hint : Integrable (fun ω => Real.exp (t * (∑ i, Y i) ω)) μ :=
    hYind.integrable_exp_mul_sum hYm (fun i _ => (hbound i).1)
  have hcher := measure_ge_le_exp_mul_mgf a ht0 hint
  have hmgf : mgf (∑ i, Y i) μ t = ∏ i, mgf (Y i) μ t := hYind.mgf_sum hYm Finset.univ
  have hprod : ∏ i, mgf (Y i) μ t ≤ ∏ i, Real.exp (2 * t / p i) :=
    Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => (hbound i).2)
  have hexp : Real.exp (-t * a) * ∏ i, Real.exp (2 * t / p i) = ε := by
    rw [← Real.exp_sum, ← Real.exp_add]
    have hsum : ∑ i, 2 * t / p i = ps * ∑ i, 1 / p i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ht]; field_simp
    have hlog : Real.log (1 / ε) = - Real.log ε := by
      rw [one_div, Real.log_inv]
    have : -t * a + ∑ i, 2 * t / p i = Real.log ε := by
      rw [hsum, ha, hlog, ht]
      field_simp
      ring
    rw [this, Real.exp_log hε0]
  have hreal : μ.real {ω | a ≤ (∑ i, Y i) ω} ≤ ε := by
    calc μ.real {ω | a ≤ (∑ i, Y i) ω} ≤ Real.exp (-t * a) * mgf (∑ i, Y i) μ t := hcher
      _ ≤ Real.exp (-t * a) * ∏ i, Real.exp (2 * t / p i) := by
          rw [hmgf]; exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = ε := hexp
  have hsub : {ω | a < ∑ i, (Z i ω : ℝ)} ⊆ {ω | a ≤ (∑ i, Y i) ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Finset.sum_apply, hY] at hω ⊢
    exact hω.le
  calc μ {ω | a < ∑ i, (Z i ω : ℝ)} ≤ μ {ω | a ≤ (∑ i, Y i) ω} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | a ≤ (∑ i, Y i) ω}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hreal
