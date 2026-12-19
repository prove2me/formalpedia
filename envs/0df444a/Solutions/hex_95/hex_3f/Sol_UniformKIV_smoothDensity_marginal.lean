-- Prove2me | solution 1 for UniformKIV.smoothDensity_marginal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:31:25.837784+00:00
-- url     : https://prove2.me/submissions/96605925-19be-419b-95d6-cbc73973c100

import Mathlib
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity

open MeasureTheory UniformKIV

namespace ZMarg

lemma norm_snoc {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) (s : ℝ) (X : EuclideanSpace ℝ (Fin (m+1))) :
    ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp w) s) - X‖ ^ 2 =
      ‖w - WithLp.toLp 2 (Fin.init (WithLp.ofLp X))‖ ^ 2 + (s - X (Fin.last m)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Fin.init, Real.norm_eq_abs, sq_abs]

lemma init_sum {m n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin (m+1))) (r : ℝ) :
    WithLp.toLp 2 (Fin.init (WithLp.ofLp (r • ∑ i, x i))) =
      r • ∑ i, WithLp.toLp 2 (Fin.init (WithLp.ofLp (x i))) := by
  ext j; simp [Fin.init]

lemma gint (β : ℝ) (hβ : β ≠ 0) (c : ℝ) :
    ∫ s : ℝ, Real.exp (-(s - c) ^ 2 / (2 * β ^ 2)) = Real.sqrt (2 * Real.pi) * |β| := by
  have hb : 0 < β ^ 2 := by positivity
  rw [integral_sub_right_eq_self (fun s => Real.exp (-s ^ 2 / (2 * β ^ 2))) c]
  have e : ∀ s : ℝ, -s ^ 2 / (2 * β ^ 2) = -(1 / (2 * β ^ 2)) * s ^ 2 := fun s => by ring
  simp_rw [e]
  rw [integral_gaussian, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

end ZMarg

open ZMarg

theorem solution {m : ℕ} (n : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ν] (β : ℝ) (hβ : β ≠ 0)
    (w : EuclideanSpace ℝ (Fin m)) :
    ∫ s, smoothDensity n ν β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp w) s)) =
      smoothDensity n (ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β w := by
  have hb : 0 < β ^ 2 := by positivity
  have hPc : Continuous fun y : EuclideanSpace ℝ (Fin (m+1)) =>
      WithLp.toLp 2 (Fin.init (WithLp.ofLp y)) := by fun_prop
  unfold smoothDensity
  have hg : Measurable fun (x : Fin n → EuclideanSpace ℝ (Fin (m+1))) (i : Fin n) =>
      WithLp.toLp 2 (Fin.init (WithLp.ofLp (x i))) :=
    measurable_pi_lambda _ fun i => hPc.measurable.comp (measurable_pi_apply i)
  rw [← Measure.pi_map_pi (fun _ => hPc.measurable.aemeasurable),
    integral_map hg.aemeasurable (by fun_prop)]
  -- abbreviations
  set c : ℝ := (Real.sqrt (2 * Real.pi) * |β|)⁻¹ with hc
  have hc0 : 0 < Real.sqrt (2 * Real.pi) * |β| := by positivity
  let A : (Fin n → EuclideanSpace ℝ (Fin (m+1))) → ℝ := fun x =>
    Real.exp (-‖w - WithLp.toLp 2 (Fin.init (WithLp.ofLp ((Real.sqrt n)⁻¹ • ∑ i, x i)))‖ ^ 2 /
      (2 * β ^ 2))
  let T : (Fin n → EuclideanSpace ℝ (Fin (m+1))) → ℝ := fun x =>
    ((Real.sqrt n)⁻¹ • ∑ i, x i) (Fin.last m)
  have hAc : Continuous A := by fun_prop
  have hTc : Continuous T := by fun_prop
  let f : ℝ → (Fin n → EuclideanSpace ℝ (Fin (m+1))) → ℝ := fun s x =>
    c ^ (m + 1) * A x * Real.exp (-(s - T x) ^ 2 / (2 * β ^ 2))
  have hpt : ∀ s x, c ^ (m + 1) * Real.exp (-‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
      (WithLp.ofLp w) s) - (Real.sqrt n)⁻¹ • ∑ i, x i‖ ^ 2 / (2 * β ^ 2)) = f s x := by
    intro s x
    simp only [f, A, T]
    rw [norm_snoc, mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [hpt]
  have hfc : Continuous (Function.uncurry f) := by
    simp only [f]; fun_prop
  have hint_s : ∀ x, ∫ s, f s x = c ^ m * A x := by
    intro x
    simp only [f]
    rw [integral_const_mul, gint β hβ]
    rw [hc, pow_succ]; field_simp
  have hfi : Integrable (Function.uncurry f) (volume.prod (Measure.pi fun _ : Fin n => ν)) := by
    refine (integrable_prod_iff' hfc.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · simp only [Function.uncurry_apply_pair, f]
      refine Integrable.const_mul ?_ _
      have := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * β ^ 2))).comp_sub_right (T x)
      refine this.congr (Filter.Eventually.of_forall fun s => ?_)
      congr 1; ring
    · have e : (fun x => ∫ s, ‖Function.uncurry f (s, x)‖) = fun x => c ^ m * A x := by
        funext x
        rw [← hint_s x]
        congr 1; funext s
        simp only [Function.uncurry_apply_pair, f, Real.norm_eq_abs]
        exact abs_of_nonneg (by positivity)
      rw [e]
      refine Integrable.of_bound (hAc.const_smul (c ^ m)).aestronglyMeasurable (c ^ m) ?_
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [A, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      calc c ^ m * Real.exp _ ≤ c ^ m * 1 := by
            gcongr
            rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
        _ = c ^ m := mul_one _
  rw [integral_integral_swap hfi]
  simp_rw [hint_s]
  congr 1; funext x
  simp only [A]
  rw [init_sum]
