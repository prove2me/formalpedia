-- Prove2me | solution 1 for DetTerminalEmbedding1373.Real.sign_pattern_exists
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T17:44:28.132219+00:00
-- url     : https://prove2.me/submissions/400c7d7c-dfe3-48e9-aa7b-fe8c85c0bb63

import Definitions.hex_b6.hex_54.Def_DetTerminalEmbedding1373_Real_potential
import Theorems.hex_32.hex_8b.Thm_DetTerminalEmbedding1373_Real_initial_potential
import Theorems.hex_ee.hex_a0.Thm_DetTerminalEmbedding1373_Real_potential_certifies_tests

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DetTerminalEmbedding1373.Real

private noncomputable abbrev gamma1 : Measure ℝ := gaussianReal 0 1

private lemma lintegral_exp_linear_gamma1 (α : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (α * x)) ∂gamma1 =
      ENNReal.ofReal (Real.exp (α ^ 2 / 2)) := by
  have hEq : gamma1 = volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    have h := gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)
    simpa [gamma1, gaussianPDF_def] using h
  rw [hEq, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDFReal 0 1).ennreal_ofReal (by fun_prop)]
  have hprod : ∀ x : ℝ, ((fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) *
      (fun x => ENNReal.ofReal (Real.exp (α * x)))) x =
      ENNReal.ofReal (Real.exp (α ^ 2 / 2)) * ENNReal.ofReal (gaussianPDFReal α 1 x) := by
    intro x
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
      ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    congr 1
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, sub_zero, mul_one]
    have hmul : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (α * x) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * Real.exp (α * x)) := by ring
    have hmul2 : Real.exp (α ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - α) ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (α ^ 2 / 2) * Real.exp (-(x - α) ^ 2 / 2)) := by ring
    rw [hmul, hmul2, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  simp_rw [hprod]
  rw [lintegral_const_mul _ (measurable_gaussianPDFReal α 1).ennreal_ofReal]
  have hnorm : ∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal α 1 x) ∂volume = 1 := by
    have h := gaussianReal_of_var_ne_zero α (by norm_num : (1 : NNReal) ≠ 0)
    have huniv : (gaussianReal α 1) Set.univ = 1 := measure_univ
    rw [h, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    simpa [gaussianPDF_def] using huniv
  rw [hnorm, mul_one]

private lemma exp_add_exp_neg_le (α : ℝ) :
    Real.exp α + Real.exp (-α) ≤ 2 * Real.exp (α ^ 2 / 2) := by
  suffices h : ∀ x : ℝ, 0 ≤ x →
      Real.exp (x - x ^ 2 / 2) + Real.exp (-x - x ^ 2 / 2) ≤ 2 by
    have hα : Real.exp (|α| - |α| ^ 2 / 2) + Real.exp (-|α| - |α| ^ 2 / 2) ≤ 2 :=
      h |α| (abs_nonneg α)
    have hsymm : Real.exp (|α| - |α| ^ 2 / 2) + Real.exp (-|α| - |α| ^ 2 / 2) =
        Real.exp (α - α ^ 2 / 2) + Real.exp (-α - α ^ 2 / 2) := by
      rcases le_or_gt 0 α with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, neg_neg, neg_sq, add_comm]
    rw [hsymm] at hα
    have hpos : 0 < Real.exp (α ^ 2 / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hα (le_of_lt hpos)
    have hL : (Real.exp (α - α ^ 2 / 2) + Real.exp (-α - α ^ 2 / 2)) * Real.exp (α ^ 2 / 2) =
        Real.exp α + Real.exp (-α) := by
      rw [add_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> congr 1 <;> ring
    linarith
  intro x₀ hx₀
  have hh1 : ∀ x : ℝ, 0 ≤ x → (1 - 2 * x) * Real.exp (2 * x) - 1 ≤ 0 := by
    intro x hx
    let h1 : ℝ → ℝ := fun t => (1 - 2 * t) * Real.exp (2 * t) - 1
    have hanti : AntitoneOn h1 (Set.Icc 0 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) ?_ ?_ ?_
      · exact (by fun_prop : Continuous h1).continuousOn
      · exact (by fun_prop : Differentiable ℝ h1).differentiableOn
      · intro t ht
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have hd1 : HasDerivAt (fun u : ℝ => 1 - 2 * u) (-2) t := by
          have := ((hasDerivAt_id t).const_mul 2).const_sub (1 : ℝ)
          simpa using this
        have hd2 : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (Real.exp (2 * t) * 2) t := by
          have := ((hasDerivAt_id t).const_mul 2).exp
          simpa using this
        have hdh1 : HasDerivAt h1 (-2 * Real.exp (2 * t) + (1 - 2 * t) * (Real.exp (2 * t) * 2)) t :=
          (hd1.mul hd2).sub_const 1
        rw [hdh1.deriv]
        have hcalc : -2 * Real.exp (2 * t) + (1 - 2 * t) * (Real.exp (2 * t) * 2) =
            -(4 * t * Real.exp (2 * t)) := by ring
        rw [hcalc]
        exact neg_nonpos.mpr (by positivity)
    have hle := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    simpa [h1] using hle
  have hh2 : ∀ x : ℝ, 0 ≤ x → (1 - x) * Real.exp (2 * x) - (1 + x) ≤ 0 := by
    intro x hx
    let h2 : ℝ → ℝ := fun t => (1 - t) * Real.exp (2 * t) - (1 + t)
    have hanti : AntitoneOn h2 (Set.Icc 0 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) ?_ ?_ ?_
      · exact (by fun_prop : Continuous h2).continuousOn
      · exact (by fun_prop : Differentiable ℝ h2).differentiableOn
      · intro t ht
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have hd1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
          (hasDerivAt_id t).const_sub (1 : ℝ)
        have hd2 : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (Real.exp (2 * t) * 2) t := by
          have := ((hasDerivAt_id t).const_mul 2).exp
          simpa using this
        have hd3 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have hdh2 : HasDerivAt h2 (-1 * Real.exp (2 * t) + (1 - t) * (Real.exp (2 * t) * 2) - 1) t :=
          (hd1.mul hd2).sub hd3
        rw [hdh2.deriv]
        have hcalc : -1 * Real.exp (2 * t) + (1 - t) * (Real.exp (2 * t) * 2) - 1 =
            (1 - 2 * t) * Real.exp (2 * t) - 1 := by ring
        rw [hcalc]
        exact hh1 t ht0
    have hle := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    simpa [h2] using hle
  let g : ℝ → ℝ := fun t => Real.exp (t - t ^ 2 / 2) + Real.exp (-t - t ^ 2 / 2)
  have hanti : AntitoneOn g (Set.Icc 0 x₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x₀) ?_ ?_ ?_
    · exact (by fun_prop : Continuous g).continuousOn
    · exact (by fun_prop : Differentiable ℝ g).differentiableOn
    · intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have hd_sq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have hd1 : HasDerivAt (fun u : ℝ => Real.exp (u - u ^ 2 / 2))
          (Real.exp (t - t ^ 2 / 2) * (1 - t)) t :=
        ((hasDerivAt_id t).sub hd_sq).exp
      have hd2 : HasDerivAt (fun u : ℝ => Real.exp (-u - u ^ 2 / 2))
          (Real.exp (-t - t ^ 2 / 2) * (-1 - t)) t :=
        ((hasDerivAt_id t).neg.sub hd_sq).exp
      have hdg : HasDerivAt g (Real.exp (t - t ^ 2 / 2) * (1 - t) +
          Real.exp (-t - t ^ 2 / 2) * (-1 - t)) t := hd1.add hd2
      rw [hdg.deriv]
      have hfactor : Real.exp (t - t ^ 2 / 2) * (1 - t) + Real.exp (-t - t ^ 2 / 2) * (-1 - t) =
          Real.exp (-t - t ^ 2 / 2) * ((1 - t) * Real.exp (2 * t) - (1 + t)) := by
        have hexp : Real.exp (t - t ^ 2 / 2) = Real.exp (-t - t ^ 2 / 2) * Real.exp (2 * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [hfactor]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (hh2 t ht0)
  have hle := hanti ⟨le_rfl, hx₀⟩ ⟨hx₀, le_rfl⟩ hx₀
  have hg0 : g 0 = 2 := by simp [g]; norm_num
  rwa [hg0] at hle

private def splitCoordEquiv {ι : Type*} [DecidableEq ι] (p : ι) :
    (ι → ℝ) ≃ᵐ ℝ × ({q : ι // q ≠ p} → ℝ) where
  toFun g := (g p, fun q => g q.1)
  invFun r q := if h : q = p then r.1 else r.2 ⟨q, h⟩
  left_inv g := by
    ext q; by_cases h : q = p <;> simp [h]
  right_inv r := by
    ext
    · simp
    · rename_i q; simp [q.2]
  measurable_toFun := (measurable_pi_apply p).prodMk
    (measurable_pi_lambda _ fun q => measurable_pi_apply q.1)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun q => ?_
    show Measurable (fun r : ℝ × ({q : ι // q ≠ p} → ℝ) => if h : q = p then r.1 else r.2 ⟨q, h⟩)
    by_cases h : q = p
    · convert measurable_fst using 1
      ext r; simp [h]
    · convert (measurable_pi_apply (⟨q, h⟩ : {q : ι // q ≠ p})).comp measurable_snd using 1
      ext r; simp [h]

private lemma measurePreserving_splitCoordEquiv_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) :
    MeasurePreserving (splitCoordEquiv p).symm
      (gamma1.prod (Measure.pi fun _ : {q : ι // q ≠ p} => gamma1))
      (Measure.pi fun _ : ι => gamma1) := by
  refine ⟨(splitCoordEquiv p).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (splitCoordEquiv p).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (splitCoordEquiv p).symm ⁻¹' (Set.univ.pi s) =
      s p ×ˢ Set.univ.pi (fun q : {q : ι // q ≠ p} => s q.1) := by
    ext ⟨x, r⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, splitCoordEquiv]
    constructor
    · intro h
      refine ⟨by simpa using h p, fun q => ?_⟩
      simpa [q.2] using h q.1
    · rintro ⟨hp, hr⟩ q
      by_cases hq : q = p
      · subst hq; simpa using hp
      · simpa [hq] using hr ⟨q, hq⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun q : ι => gamma1 (s q)) (Finset.mem_univ p)]
  congr 1
  refine (Finset.prod_bij (fun (q : {q : ι // q ≠ p}) _ => q.1)
    (fun q _ => Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩)
    (fun q₁ _ q₂ _ h => Subtype.ext h)
    (fun q hq => ⟨⟨q, (Finset.mem_erase.mp hq).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl))

private lemma quadratic_affine_in_coord {m d : ℕ} (v : E d)
    (σ : Fin m × Fin d → Option Bool) (p : Fin m × Fin d) (hp : σ p = none)
    (r : {q : Fin m × Fin d // q ≠ p} → ℝ) :
    ∃ A B : ℝ, ∀ x : ℝ,
      quadratic v (fillSigns σ ((splitCoordEquiv p).symm (x, r))) = A + B * x := by
  let f0 : Fin m × Fin d → ℝ := fillSigns σ ((splitCoordEquiv p).symm (0, r))
  have hf_eq : ∀ (x : ℝ) (q : Fin m × Fin d),
      fillSigns σ ((splitCoordEquiv p).symm (x, r)) q = if q = p then x else f0 q := by
    intro x q
    by_cases hq : q = p
    · subst hq; simp [fillSigns, hp, splitCoordEquiv]
    · simp [f0, fillSigns, splitCoordEquiv, hq]
  let i₀ := p.1
  let j₀ := p.2
  let S : ℝ := ∑ j ∈ Finset.univ.erase j₀, v j * f0 (i₀, j)
  let A : ℝ := quadratic v f0
  let B : ℝ := (m : ℝ)⁻¹ * (2 * v j₀ * S)
  refine ⟨A, B, fun x => ?_⟩
  dsimp only [A, B]
  unfold quadratic
  rw [mul_assoc, ← mul_add]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hother : ∀ i ∈ Finset.univ.erase i₀,
      ((∑ j : Fin d, v j * fillSigns σ ((splitCoordEquiv p).symm (x, r)) (i, j)) ^ 2 -
        ∑ j : Fin d, (v j) ^ 2 * (fillSigns σ ((splitCoordEquiv p).symm (x, r)) (i, j)) ^ 2) =
      ((∑ j : Fin d, v j * f0 (i, j)) ^ 2 - ∑ j : Fin d, (v j) ^ 2 * (f0 (i, j)) ^ 2) := by
    intro i hi
    have hne : ∀ j : Fin d, (i, j) ≠ p := fun j h =>
      (Finset.mem_erase.mp hi).1 (congrArg Prod.fst h)
    have hcongr : ∀ j : Fin d, fillSigns σ ((splitCoordEquiv p).symm (x, r)) (i, j) = f0 (i, j) := by
      intro j; rw [hf_eq, if_neg (hne j)]
    simp_rw [hcongr]
  rw [Finset.sum_congr rfl hother]
  have hf0_p : f0 (i₀, j₀) = 0 := by
    show fillSigns σ ((splitCoordEquiv p).symm (0, r)) p = 0
    simp [fillSigns, hp, splitCoordEquiv]
  have hrow_x :
      (∑ j : Fin d, v j * fillSigns σ ((splitCoordEquiv p).symm (x, r)) (i₀, j)) ^ 2 -
        ∑ j : Fin d, (v j) ^ 2 * (fillSigns σ ((splitCoordEquiv p).symm (x, r)) (i₀, j)) ^ 2 =
      ((∑ j : Fin d, v j * f0 (i₀, j)) ^ 2 - ∑ j : Fin d, (v j) ^ 2 * (f0 (i₀, j)) ^ 2) +
        2 * v j₀ * S * x := by
    have hsum_x : ∑ j : Fin d, v j * fillSigns σ ((splitCoordEquiv p).symm (x, r)) (i₀, j) =
        v j₀ * x + S := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      congr 1
      · have : (i₀, j₀) = p := rfl
        rw [hf_eq, if_pos this]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hne : (i₀, j) ≠ p := fun h => (Finset.mem_erase.mp hj).1 (congrArg Prod.snd h)
        rw [hf_eq, if_neg hne]
    have hsum_0 : ∑ j : Fin d, v j * f0 (i₀, j) = S := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hf0_p, mul_zero, zero_add]
    have hsq_x : ∑ j : Fin d, (v j) ^ 2 * (fillSigns σ ((splitCoordEquiv p).symm (x, r)) (i₀, j)) ^ 2 =
        (v j₀) ^ 2 * x ^ 2 + ∑ j ∈ Finset.univ.erase j₀, (v j) ^ 2 * (f0 (i₀, j)) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      congr 1
      · have : (i₀, j₀) = p := rfl
        rw [hf_eq, if_pos this]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hne : (i₀, j) ≠ p := fun h => (Finset.mem_erase.mp hj).1 (congrArg Prod.snd h)
        rw [hf_eq, if_neg hne]
    have hsq_0 : ∑ j : Fin d, (v j) ^ 2 * (f0 (i₀, j)) ^ 2 =
        ∑ j ∈ Finset.univ.erase j₀, (v j) ^ 2 * (f0 (i₀, j)) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hf0_p, zero_pow two_ne_zero,
        mul_zero, zero_add]
    rw [hsum_x, hsum_0, hsq_x, hsq_0]; ring
  rw [hrow_x]; ring

private lemma fillSigns_update_eq {m d : ℕ}
    (σ : Fin m × Fin d → Option Bool) (p : Fin m × Fin d) (hp : σ p = none)
    (b : Bool) (x : ℝ) (r : {q : Fin m × Fin d // q ≠ p} → ℝ) :
    fillSigns (Function.update σ p (some b)) ((splitCoordEquiv p).symm (x, r)) =
      fillSigns σ ((splitCoordEquiv p).symm (if b then (1 : ℝ) else -1, r)) := by
  ext q
  by_cases hq : q = p
  · subst hq; simp [fillSigns, hp, splitCoordEquiv]
  · simp [fillSigns, splitCoordEquiv, hq]

private lemma measurable_fillSigns {m d : ℕ} (σ : Fin m × Fin d → Option Bool) :
    Measurable (fillSigns σ) := by
  refine measurable_pi_lambda _ fun q => ?_
  unfold fillSigns
  cases σ q with
  | none => exact measurable_pi_apply q
  | some b => exact measurable_const

private lemma measurable_psi_integrand {m d : ℕ} (v : E d) (δ : ℝ)
    (σ : Fin m × Fin d → Option Bool) (positive : Bool) :
    Measurable (fun g : Fin m × Fin d → ℝ =>
      ENNReal.ofReal (Real.exp (-lambda m δ * δ +
        (if positive then lambda m δ else -lambda m δ) * quadratic v (fillSigns σ g)))) := by
  have hq : Measurable (fun g : Fin m × Fin d → ℝ => quadratic v (fillSigns σ g)) := by
    unfold quadratic
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    refine ((Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((measurable_pi_apply (i, j)).comp (measurable_fillSigns σ))).pow_const 2).sub ?_
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (((measurable_pi_apply (i, j)).comp (measurable_fillSigns σ)).pow_const 2)
  exact ((measurable_const.add (measurable_const.mul hq)).exp).ennreal_ofReal

private lemma psi_step_le {m d : ℕ} (v : E d) (δ : ℝ)
    (σ : Fin m × Fin d → Option Bool) (p : Fin m × Fin d) (hp : σ p = none) (positive : Bool) :
    psi v δ (Function.update σ p (some true)) positive +
      psi v δ (Function.update σ p (some false)) positive ≤
      2 * psi v δ σ positive := by
  let mp := measurePreserving_splitCoordEquiv_symm p
  let μ' : Measure ({q : Fin m × Fin d // q ≠ p} → ℝ) := Measure.pi fun _ => gamma1
  have hprob_g : IsProbabilityMeasure gamma1 := inferInstance
  have hprob' : IsProbabilityMeasure μ' := by dsimp [μ']; infer_instance
  let F : (Fin m × Fin d → Option Bool) → (Fin m × Fin d → ℝ) → ℝ≥0∞ :=
    fun τ g => ENNReal.ofReal (Real.exp (-lambda m δ * δ +
      (if positive then lambda m δ else -lambda m δ) * quadratic v (fillSigns τ g)))
  have hF_pair_meas : ∀ τ : Fin m × Fin d → Option Bool,
      Measurable (fun a : ℝ × ({q : Fin m × Fin d // q ≠ p} → ℝ) =>
        F τ ((splitCoordEquiv p).symm a)) := fun τ =>
    (measurable_psi_integrand v δ τ positive).comp (splitCoordEquiv p).symm.measurable
  have hpsi_eq : ∀ τ : Fin m × Fin d → Option Bool,
      psi v δ τ positive = ∫⁻ r : {q : Fin m × Fin d // q ≠ p} → ℝ,
        (∫⁻ x : ℝ, F τ ((splitCoordEquiv p).symm (x, r)) ∂gamma1) ∂μ' := by
    intro τ
    unfold psi
    change ∫⁻ g, F τ g ∂gaussianCoordinates m d = _
    have hmap : (gamma1.prod μ').map (splitCoordEquiv p).symm = gaussianCoordinates m d :=
      mp.map_eq
    rw [← hmap, lintegral_map (measurable_psi_integrand v δ τ positive)
      (splitCoordEquiv p).symm.measurable]
    exact lintegral_prod_symm (fun a => F τ ((splitCoordEquiv p).symm a))
      (hF_pair_meas τ).aemeasurable
  rw [hpsi_eq, hpsi_eq, hpsi_eq]
  have hmeas_inner : ∀ τ : Fin m × Fin d → Option Bool,
      Measurable (fun r : {q : Fin m × Fin d // q ≠ p} → ℝ =>
        ∫⁻ x : ℝ, F τ ((splitCoordEquiv p).symm (x, r)) ∂gamma1) := fun τ =>
    Measurable.lintegral_prod_left (f := fun x r => F τ ((splitCoordEquiv p).symm (x, r)))
      (hF_pair_meas τ)
  rw [← lintegral_add_left (hmeas_inner _), ← lintegral_const_mul 2 (hmeas_inner _)]
  refine lintegral_mono fun r => ?_
  rcases quadratic_affine_in_coord v σ p hp r with ⟨A, B, hAB⟩
  let sgn : ℝ := if positive then lambda m δ else -lambda m δ
  let c₀ : ℝ := -lambda m δ * δ + sgn * A
  let α : ℝ := sgn * B
  have hF_eval : ∀ x : ℝ,
      F σ ((splitCoordEquiv p).symm (x, r)) =
        ENNReal.ofReal (Real.exp c₀) * ENNReal.ofReal (Real.exp (α * x)) := by
    intro x
    dsimp only [F, c₀, α, sgn]
    rw [hAB x, ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add]
    congr 2; ring
  have hF_true : ∀ x : ℝ,
      F (Function.update σ p (some true)) ((splitCoordEquiv p).symm (x, r)) =
        ENNReal.ofReal (Real.exp c₀) * ENNReal.ofReal (Real.exp α) := by
    intro x
    have hEq : F (Function.update σ p (some true)) ((splitCoordEquiv p).symm (x, r)) =
        F σ ((splitCoordEquiv p).symm (1, r)) := by
      dsimp only [F]
      rw [fillSigns_update_eq σ p hp true x r]
      rfl
    rw [hEq, hF_eval 1, mul_one]
  have hF_false : ∀ x : ℝ,
      F (Function.update σ p (some false)) ((splitCoordEquiv p).symm (x, r)) =
        ENNReal.ofReal (Real.exp c₀) * ENNReal.ofReal (Real.exp (-α)) := by
    intro x
    have hEq : F (Function.update σ p (some false)) ((splitCoordEquiv p).symm (x, r)) =
        F σ ((splitCoordEquiv p).symm (-1, r)) := by
      dsimp only [F]
      rw [fillSigns_update_eq σ p hp false x r]
      rfl
    rw [hEq, hF_eval (-1), mul_neg, mul_one]
  simp_rw [hF_true, hF_false, hF_eval]
  rw [lintegral_const, lintegral_const, measure_univ, mul_one, mul_one,
    lintegral_const_mul _ (by fun_prop), lintegral_exp_linear_gamma1 α]
  have h2 : (2 : ℝ≥0∞) * (ENNReal.ofReal (Real.exp c₀) * ENNReal.ofReal (Real.exp (α ^ 2 / 2))) =
      ENNReal.ofReal (Real.exp c₀) * ENNReal.ofReal (2 * Real.exp (α ^ 2 / 2)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    ring
  rw [h2, ← mul_add, ← ENNReal.ofReal_add (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))]
  gcongr
  exact exp_add_exp_neg_le α

private lemma totalPotential_step_exists {L m d : ℕ} (v : Fin L → E d) (δ : Fin L → ℝ)
    (σ : Fin m × Fin d → Option Bool) (p : Fin m × Fin d) (hp : σ p = none) :
    ∃ b : Bool, totalPotential v δ (Function.update σ p (some b)) ≤ totalPotential v δ σ := by
  have hsum : totalPotential v δ (Function.update σ p (some true)) +
      totalPotential v δ (Function.update σ p (some false)) ≤
      2 * totalPotential v δ σ := by
    unfold totalPotential
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have ht := psi_step_le (v j) (δ j) σ p hp true
    have hf := psi_step_le (v j) (δ j) σ p hp false
    have hL : (psi (v j) (δ j) (Function.update σ p (some true)) true +
          psi (v j) (δ j) (Function.update σ p (some true)) false) +
        (psi (v j) (δ j) (Function.update σ p (some false)) true +
          psi (v j) (δ j) (Function.update σ p (some false)) false) =
        (psi (v j) (δ j) (Function.update σ p (some true)) true +
          psi (v j) (δ j) (Function.update σ p (some false)) true) +
        (psi (v j) (δ j) (Function.update σ p (some true)) false +
          psi (v j) (δ j) (Function.update σ p (some false)) false) := by ring
    rw [hL, mul_add]
    exact add_le_add ht hf
  by_cases htop : totalPotential v δ σ = ⊤
  · exact ⟨true, htop ▸ le_top⟩
  · by_contra hno
    push Not at hno
    have hlt_t : totalPotential v δ σ < totalPotential v δ (Function.update σ p (some true)) :=
      hno true
    have hlt_f : totalPotential v δ σ < totalPotential v δ (Function.update σ p (some false)) :=
      hno false
    have hadd : totalPotential v δ σ + totalPotential v δ σ <
        totalPotential v δ (Function.update σ p (some true)) +
          totalPotential v δ (Function.update σ p (some false)) :=
      ENNReal.add_lt_add hlt_t hlt_f
    rw [← two_mul] at hadd
    exact not_le_of_gt hadd hsum

private lemma exists_full_sign_le {L m d : ℕ} (v : Fin L → E d) (δ : Fin L → ℝ) :
    ∀ k : ℕ, ∀ σ : Fin m × Fin d → Option Bool,
      (Finset.univ.filter (fun p : Fin m × Fin d => σ p = none)).card = k →
      ∃ σ' : Fin m → Fin d → Bool,
        totalPotential v δ (fun ij => some (σ' ij.1 ij.2)) ≤ totalPotential v δ σ := by
  intro k
  induction k with
  | zero =>
    intro σ hk
    have hnone : ∀ p : Fin m × Fin d, σ p ≠ none := by
      intro p hp
      have hmem : p ∈ Finset.univ.filter (fun q : Fin m × Fin d => σ q = none) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
      have hpos : 0 < (Finset.univ.filter (fun q : Fin m × Fin d => σ q = none)).card :=
        Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    refine ⟨fun i j => (σ (i, j)).getD false, ?_⟩
    have heq : (fun ij : Fin m × Fin d => some ((σ (ij.1, ij.2)).getD false)) = σ := by
      ext ⟨i, j⟩
      cases h : σ (i, j) with
      | none => exact absurd h (hnone (i, j))
      | some b => rfl
    rw [heq]
  | succ k ih =>
    intro σ hk
    have hnonempty : (Finset.univ.filter (fun p : Fin m × Fin d => σ p = none)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hnonempty with ⟨p, hp_mem⟩
    have hp : σ p = none := (Finset.mem_filter.mp hp_mem).2
    rcases totalPotential_step_exists v δ σ p hp with ⟨b, hb⟩
    let σ1 := Function.update σ p (some b)
    have hfilter : Finset.univ.filter (fun q : Fin m × Fin d => σ1 q = none) =
        (Finset.univ.filter (fun q : Fin m × Fin d => σ q = none)).erase p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, σ1]
      by_cases hq : q = p
      · subst hq; simp
      · simp [hq]
    have hcard : (Finset.univ.filter (fun q : Fin m × Fin d => σ1 q = none)).card = k := by
      rw [hfilter, Finset.card_erase_of_mem hp_mem, hk]
      omega
    rcases ih σ1 hcard with ⟨σ', hσ'⟩
    exact ⟨σ', hσ'.trans hb⟩

end DetTerminalEmbedding1373.Real

theorem solution {L m d : ℕ} (v : Fin L → DetTerminalEmbedding1373.Real.E d) (δ : Fin L → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) (hδ : ∀ j, 0 < δ j ∧ δ j ≤ 1)
    (hbudget : DetTerminalEmbedding1373.Real.TestBudget m δ) :
    ∃ σ : Fin m → Fin d → Bool, ∀ j, |‖DetTerminalEmbedding1373.Real.signProjection σ (v j)‖ ^ 2 - 1| < δ j := by
  open DetTerminalEmbedding1373.Real in
  have hinit : totalPotential (m := m) v δ (fun _ => none) < (1 / 2 : ℝ≥0∞) :=
    initial_potential v δ hv hδ hbudget
  rcases exists_full_sign_le v δ _ (fun _ => none) rfl with ⟨σ, hσ⟩
  refine ⟨σ, fun j => ?_⟩
  have htot : totalPotential v δ (fun ij => some (σ ij.1 ij.2)) < (1 / 2 : ℝ≥0∞) :=
    lt_of_le_of_lt hσ hinit
  have hj : psi (v j) (δ j) (fun ij => some (σ ij.1 ij.2)) true +
      psi (v j) (δ j) (fun ij => some (σ ij.1 ij.2)) false < 1 := by
    have hle : psi (v j) (δ j) (fun ij => some (σ ij.1 ij.2)) true +
        psi (v j) (δ j) (fun ij => some (σ ij.1 ij.2)) false ≤
        totalPotential v δ (fun ij => some (σ ij.1 ij.2)) :=
      Finset.single_le_sum (f := fun k =>
        psi (v k) (δ k) (fun ij => some (σ ij.1 ij.2)) true +
        psi (v k) (δ k) (fun ij => some (σ ij.1 ij.2)) false)
        (fun _ _ => bot_le) (Finset.mem_univ j)
    have hhalf_lt : (1 / 2 : ℝ≥0∞) < 1 := by
      rw [show (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ by simp]
      exact ENNReal.inv_lt_one.mpr (by norm_num)
    exact lt_of_le_of_lt hle (lt_trans htot hhalf_lt)
  exact potential_certifies_tests (v j) (δ j) (hv j) (hδ j).1 (hδ j).2 σ hj
