-- Prove2me | solution 1 for Sublemma.MO.mo_478498
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T08:18:55.838355+00:00
-- url     : https://prove2.me/submissions/d95ce6a0-76e6-4a4d-8535-988be1cef22d

import Mathlib
import Definitions.hex_4d.hex_90.Def_Sublemma_Rem_mo_478498

set_option autoImplicit false

open Problem


set_option autoImplicit false
open Problem

noncomputable section
open MvPolynomial

/-- The horizontal axis `{y = 0}` in the plane. -/
def Pset : Set (EuclideanSpace ℝ (Fin 2)) := {x | x.ofLp 1 = 0}

/-- The parabola `{y = x^2}` in the plane. -/
def Qset : Set (EuclideanSpace ℝ (Fin 2)) := {x | x.ofLp 1 = x.ofLp 0 * x.ofLp 0}

lemma isSemialg_Pset : IsSemialgebraic Pset := by
  refine ⟨1, fun _ => [X 1], fun _ => [], ?_⟩
  ext x
  simp [Pset]

lemma isSemialg_Qset : IsSemialgebraic Qset := by
  refine ⟨1, fun _ => [X 1 - X 0 * X 0], fun _ => [], ?_⟩
  ext x
  simp [Qset, sub_eq_zero]

lemma inter_eq : Pset ∩ Qset = {0} := by
  ext x
  constructor
  · rintro ⟨hP, hQ⟩
    simp only [Pset, Set.mem_ofPred_eq] at hP
    simp only [Qset, Set.mem_ofPred_eq] at hQ
    rw [hP] at hQ
    have h0 : x.ofLp 0 = 0 := by
      rcases mul_eq_zero.1 hQ.symm with h | h <;> exact h
    simp only [Set.mem_singleton_iff]
    ext i
    fin_cases i <;> simpa using by first | exact h0 | exact hP
  · rintro rfl
    exact ⟨by simp [Pset], by simp [Qset]⟩

/-- The test point `(t, 0)`, which lies on the axis `Pset`. -/
def pt (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]

/-- The point `(t, t^2)`, which lies on the parabola `Qset`. -/
def par (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t * t]

lemma pt_mem_P (t : ℝ) : pt t ∈ Pset := by simp [Pset, pt]

lemma par_mem_Q (t : ℝ) : par t ∈ Qset := by simp [Qset, par]

lemma zero_mem_Q : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Qset := by simp [Qset]

/-- `dist ((t,0), (0,0)) = |t|`. -/
lemma dist_pt_zero (t : ℝ) : dist (pt t) 0 = |t| := by
  rw [EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

/-- `dist ((t,0), (t,t^2)) = t^2`. -/
lemma dist_pt_par (t : ℝ) : dist (pt t) (par t) = t * t := by
  rw [EuclideanSpace.dist_eq]
  simp only [pt, par, Fin.sum_univ_two, Real.dist_eq]
  norm_num
  exact Real.sqrt_sq (mul_self_nonneg t)

/-- At the test point `(t,0)`: the left side is exactly `|t| ^ θ`, the distance to `Pset`
is `0`, so any upper bound `u` for the distance to `Qset` bounds the right side. -/
lemma key_bound {C θ : ℝ} (hC : 0 < C)
    (h : ∀ x : EuclideanSpace ℝ (Fin 2),
      Metric.infDist x (Pset ∩ Qset) ^ θ
        ≤ C * max (Metric.infDist x Pset) (Metric.infDist x Qset))
    (t u : ℝ) (hu : Metric.infDist (pt t) Qset ≤ u) : |t| ^ θ ≤ C * u := by
  have h1 := h (pt t)
  rw [inter_eq, Metric.infDist_singleton, dist_pt_zero,
      Metric.infDist_zero_of_mem (pt_mem_P t),
      max_eq_right Metric.infDist_nonneg] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hu hC.le)

/-- The counterexample: no pair `(C, θ)` works for the axis and the parabola. -/
lemma no_bound : ¬ ∃ C : ℝ, 0 < C ∧ ∃ θ : ℝ, 0 < θ ∧
    ∀ x : EuclideanSpace ℝ (Fin 2),
      Metric.infDist x (Pset ∩ Qset) ^ θ
        ≤ C * max (Metric.infDist x Pset) (Metric.infDist x Qset) := by
  rintro ⟨C, hC, θ, -, h⟩
  -- the scale at which the two requirements collide
  set s : ℝ := C ^ 2 + 1 with hs_def
  have hs1 : (1 : ℝ) ≤ s := by nlinarith [sq_nonneg C]
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le one_pos hs1
  have hsne : s ≠ 0 := ne_of_gt hs0
  -- far away: the origin lies on the parabola, so the distance to it is at most `s`
  have hfar : |s| ^ θ ≤ C * s := by
    refine key_bound hC h s s ?_
    calc Metric.infDist (pt s) Qset ≤ dist (pt s) 0 :=
          Metric.infDist_le_dist_of_mem zero_mem_Q
      _ = s := by rw [dist_pt_zero, abs_of_pos hs0]
  -- close in: the parabola point `(1/s, 1/s^2)` is only `1/s^2` away
  have hnear : |s⁻¹| ^ θ ≤ C * (s⁻¹ * s⁻¹) := by
    refine key_bound hC h s⁻¹ (s⁻¹ * s⁻¹) ?_
    calc Metric.infDist (pt s⁻¹) Qset ≤ dist (pt s⁻¹) (par s⁻¹) :=
          Metric.infDist_le_dist_of_mem (par_mem_Q _)
      _ = s⁻¹ * s⁻¹ := dist_pt_par _
  rw [abs_of_pos hs0] at hfar
  rw [abs_of_pos (inv_pos.2 hs0)] at hnear
  -- multiplying the two kills `θ` outright
  have hprod : s ^ θ * (s⁻¹) ^ θ ≤ (C * s) * (C * (s⁻¹ * s⁻¹)) :=
    mul_le_mul hfar hnear (Real.rpow_nonneg (le_of_lt (inv_pos.2 hs0)) θ)
      (by positivity)
  have hone : s ^ θ * (s⁻¹) ^ θ = 1 := by
    rw [← Real.mul_rpow hs0.le (le_of_lt (inv_pos.2 hs0)),
        mul_inv_cancel₀ hsne, Real.one_rpow]
  rw [hone] at hprod
  -- `1 ≤ C^2 / s` forces `s ≤ C^2`, but `s = C^2 + 1`
  have : (C * s) * (C * (s⁻¹ * s⁻¹)) = C ^ 2 * s⁻¹ := by
    field_simp
  rw [this] at hprod
  have hfinal : s ≤ C ^ 2 := by
    have h2 : 1 * s ≤ C ^ 2 * s⁻¹ * s := mul_le_mul_of_nonneg_right hprod hs0.le
    rwa [one_mul, inv_mul_cancel_right₀ hsne] at h2
  rw [hs_def] at hfinal
  linarith

/-- **Disproof of `Sublemma.MO.mo_478498`.** The Hölder-type error bound fails globally:
the axis `{y = 0}` and the parabola `{y = x^2}` meet only at the origin, where they are
tangent (forcing `θ ≥ 2`), yet both are unbounded (forcing `θ ≤ 1`). -/
theorem solution : ¬ (∀ (n : ℕ) (P Q : Set (EuclideanSpace ℝ (Fin n))),
    IsSemialgebraic P → IsSemialgebraic Q → (P ∩ Q).Nonempty →
      ∃ C : ℝ, 0 < C ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        Metric.infDist x (P ∩ Q) ^ θ ≤ C * max (Metric.infDist x P) (Metric.infDist x Q)) := by
  intro h
  exact no_bound (h 2 Pset Qset isSemialg_Pset isSemialg_Qset
    (by rw [inter_eq]; exact Set.singleton_nonempty 0))
