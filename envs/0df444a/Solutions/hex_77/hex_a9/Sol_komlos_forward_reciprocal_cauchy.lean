-- Prove2me | solution 1 for komlos_forward_reciprocal_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:01:27.231081+00:00
-- url     : https://prove2.me/submissions/6dd17311-9e81-4b58-8a56-5ff0f41d50dd

import Theorems.hex_7c.hex_ae.Thm_komlos_convex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.ENNReal.Action
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

private noncomputable def reciprocal (x : ℝ≥0∞) : ℝ := ((1 + x)⁻¹ : ℝ≥0∞).toReal

private theorem reciprocal_nonneg (x : ℝ≥0∞) : 0 ≤ reciprocal x :=
  ENNReal.toReal_nonneg

private theorem reciprocal_le_one (x : ℝ≥0∞) : reciprocal x ≤ 1 := by
  have h : (1 + x)⁻¹ ≤ (1 : ℝ≥0∞) := ENNReal.inv_le_one.mpr (by simp)
  simpa [reciprocal] using ENNReal.toReal_mono ENNReal.one_ne_top h

private theorem reciprocal_gap (x y : ℝ≥0∞) :
    (reciprocal x - reciprocal y)^2 ≤
      4 * ((reciprocal x + reciprocal y) / 2 -
        reciprocal ((2 : ℝ≥0∞)⁻¹ * (x + y))) := by
  have hx0 := reciprocal_nonneg x
  have hy0 := reciprocal_nonneg y
  have hx1 := reciprocal_le_one x
  have hy1 := reciprocal_le_one y
  have hz : reciprocal ∞ = 0 := by simp [reciprocal]
  by_cases hx : x = ∞
  · subst x
    rw [hz, show (2 : ℝ≥0∞)⁻¹ * (∞ + y) = ∞ by
      simp [ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)], hz]
    nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy1)]
  by_cases hy : y = ∞
  · subst y
    rw [hz, show (2 : ℝ≥0∞)⁻¹ * (x + ∞) = ∞ by
      simp [ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)], hz]
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  let A : ℝ := 1 + x.toReal
  let B : ℝ := 1 + y.toReal
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hAB : 0 < A + B := add_pos hA hB
  have hRx : reciprocal x = A⁻¹ := by
    unfold reciprocal A
    rw [ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top hx]
    simp
  have hRy : reciprocal y = B⁻¹ := by
    unfold reciprocal B
    rw [ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top hy]
    simp
  have hhalf : ((2 : ℝ≥0∞)⁻¹ * (x + y)) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
  have hRm : reciprocal ((2 : ℝ≥0∞)⁻¹ * (x + y)) = 2 / (A + B) := by
    unfold reciprocal A B
    rw [ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top hhalf,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_add hx hy]
    norm_num
    field_simp
    ring
  let r : ℝ := reciprocal x
  let s : ℝ := reciprocal y
  let t : ℝ := reciprocal ((2 : ℝ≥0∞)⁻¹ * (x + y))
  have hsum : 0 < r + s := by
    dsimp [r,s]
    rw [hRx,hRy]
    positivity
  have hrel : t * (r + s) = 2 * r * s := by
    dsimp [r,s,t]
    rw [hRx,hRy,hRm]
    field_simp
    ring
  have heq : 2 * (r + s) * ((r + s)/2 - t) = (r-s)^2 := by
    nlinarith [hrel]
  have hg : 0 ≤ (r+s)/2 - t := by
    by_contra! hn
    have hh := mul_neg_of_pos_of_neg (show 0 < 2*(r+s) by positivity) hn
    rw [heq] at hh
    nlinarith [sq_nonneg (r-s)]
  have hrs : r+s ≤ 2 := by dsimp [r,s]; linarith
  have hmul := mul_le_mul_of_nonneg_right (show 2*(r+s) ≤ 4 by linarith) hg
  rw [heq] at hmul
  exact hmul

theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, Measurable (X n))
    {P : Measure Ω} [IsProbabilityMeasure P] :
    ∃ Y : ℕ → Ω → ℝ≥0∞,
      (∀ n, Y n ∈ convexHull ℝ≥0∞ (Set.range fun m ↦ X (n + m))) ∧
      (∀ n, Measurable (Y n)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n m, N ≤ n → N ≤ m →
        (∫ ω, (((1 + Y n ω)⁻¹ : ℝ≥0∞).toReal -
          ((1 + Y m ω)⁻¹ : ℝ≥0∞).toReal)^2 ∂P) < ε := by
  let φ (f : Ω → ℝ≥0∞) : ℝ := ∫ ω, reciprocal (f ω) ∂P
  have hφ0 : 0 ≤ φ := fun f => integral_nonneg fun ω => reciprocal_nonneg _
  have hint (f : Ω → ℝ≥0∞) (hf : Measurable f) :
      Integrable (fun ω => reciprocal (f ω)) P := by
    have hm : Measurable (fun ω => reciprocal (f ω)) :=
      ((measurable_const.add hf).inv).ennreal_toReal
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (reciprocal_nonneg _)]
        exact reciprocal_le_one _)
  have hφ1 : ∃ M : ℝ, ∀ n, φ (X n) ≤ M := by
    refine ⟨1, fun n => ?_⟩
    have h := integral_mono (hint _ (hX n)) (integrable_const (1 : ℝ))
      (fun ω => reciprocal_le_one (X n ω))
    simpa [φ] using h
  obtain ⟨Y, hY, hgap⟩ := komlos_convex ℝ≥0 hφ0 hφ1
  have hM (n : ℕ) : Measurable (Y n) := by
    have hconv : Convex ℝ≥0 {f : Ω → ℝ≥0∞ | Measurable f} := by
      intro f hf g hg a b ha hb hab
      change Measurable (a • f + b • g)
      have hf' : Measurable (fun ω => (a : ℝ≥0∞) * f ω) :=
        measurable_const.mul hf
      have hg' : Measurable (fun ω => (b : ℝ≥0∞) * g ω) :=
        measurable_const.mul hg
      change Measurable (fun ω => a • f ω + b • g ω)
      simp only [ENNReal.smul_def, smul_eq_mul]
      exact hf'.add hg'
    apply convexHull_min (s := Set.range fun m => X (n+m)) _ hconv (hY n)
    rintro _ ⟨k,rfl⟩
    exact hX _
  have hcast (n : ℕ) : Y n ∈ convexHull ℝ≥0∞ (Set.range fun m => X (n+m)) := by
    have hc : Convex ℝ≥0 (convexHull ℝ≥0∞ (Set.range fun m => X (n+m))) := by
      intro f hf g hg a b ha hb hab
      have he : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
      have H := convex_convexHull ℝ≥0∞ (Set.range fun m => X (n+m))
        hf hg (show 0 ≤ (a : ℝ≥0∞) by simp) (show 0 ≤ (b : ℝ≥0∞) by simp) he
      simpa only [ENNReal.smul_def] using H
    exact convexHull_min (subset_convexHull ℝ≥0∞ _) hc (hY n)
  refine ⟨Y,hcast,hM,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hgap (ε/4) (by positivity)
  refine ⟨N,fun n m hn hm => ?_⟩
  let A (ω : Ω) := reciprocal (Y n ω)
  let B (ω : Ω) := reciprocal (Y m ω)
  let mid : Ω → ℝ≥0∞ := (2 : ℝ≥0)⁻¹ • (Y n + Y m)
  let C (ω : Ω) := reciprocal (mid ω)
  have hmid : Measurable mid := by
    change Measurable (fun ω => (2 : ℝ≥0)⁻¹ • (Y n ω + Y m ω))
    simp only [ENNReal.smul_def, smul_eq_mul]
    exact measurable_const.mul ((hM n).add (hM m))
  have hAi : Integrable A P := hint _ (hM n)
  have hBi : Integrable B P := hint _ (hM m)
  have hCi : Integrable C P := hint _ hmid
  have hpoint (ω : Ω) : (A ω - B ω)^2 ≤ 4*((A ω+B ω)/2-C ω) := by
    have H := reciprocal_gap (Y n ω) (Y m ω)
    change (A ω-B ω)^2 ≤ 4*((A ω+B ω)/2-
      reciprocal ((2 : ℝ≥0)⁻¹ • (Y n ω + Y m ω)))
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
    exact H
  have hR : Integrable (fun ω => 4*((A ω+B ω)/2-C ω)) P :=
    (((hAi.add hBi).div_const 2).sub hCi).const_mul 4
  have hle := integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (A ω-B ω))
    hR (Eventually.of_forall hpoint)
  let D (ω : Ω) := (A ω + B ω)/2
  have hDi : Integrable D P := (hAi.add hBi).div_const 2
  rw [integral_const_mul] at hle
  have hle' : (∫ ω, (A ω-B ω)^2 ∂P) ≤
      4 * ((∫ ω, D ω ∂P) - ∫ ω, C ω ∂P) := by
    calc
      _ ≤ 4 * (∫ ω, D ω - C ω ∂P) := hle
      _ = _ := congrArg (fun x : ℝ => 4*x) (integral_sub hDi hCi)
  have hDe : (∫ ω, D ω ∂P) = ((∫ ω, A ω ∂P) + ∫ ω, B ω ∂P)/2 := by
    unfold D
    rw [integral_div]
    exact congrArg (fun x : ℝ => x/2) (integral_add hAi hBi)
  rw [hDe] at hle'
  change (∫ ω, (A ω-B ω)^2 ∂P) < ε
  have h := hN n m hn hm
  change 2⁻¹ * (∫ ω,A ω ∂P) + 2⁻¹ * (∫ ω,B ω ∂P) -
    (∫ ω,C ω ∂P) < ε/4 at h
  linarith
