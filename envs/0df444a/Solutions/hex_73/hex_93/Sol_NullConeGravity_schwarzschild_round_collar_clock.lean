-- Prove2me | solution 1 for NullConeGravity.schwarzschild_round_collar_clock
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T06:07:08.668607+00:00
-- url     : https://prove2.me/submissions/a1a4f6cf-1540-4baa-aec9-fa3111f18bc9

import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Theorems.hex_c5.hex_0a.Thm_NullConeGravity_areal_chart_optical_transport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open GeneralRelativity GeneralRelativity.Schwarzschild
open Filter Set
open scoped BigOperators Interval Topology

private theorem metric_entry (S : SchwarzschildSpacetime) (x : Fin 4 → ℝ) (i j : Fin 4) :
    S.toCoordinateMetric.g x i j =
      if i = j then
        if i = 0 then -(S.metricFn (x 1))
        else if i = 1 then (S.metricFn (x 1))⁻¹
        else if i = 2 then (x 1)^2
        else (x 1)^2 * Real.sin (x 2)^2
      else 0 := rfl

private theorem inverse_entry (S : SchwarzschildSpacetime) (x : Fin 4 → ℝ) (i j : Fin 4) :
    S.toCoordinateMetric.ginv x i j =
      if i = j then
        if i = 0 then -(S.metricFn (x 1))⁻¹
        else if i = 1 then S.metricFn (x 1)
        else if i = 2 then ((x 1)^2)⁻¹
        else ((x 1)^2 * Real.sin (x 2)^2)⁻¹
      else 0 := rfl

private theorem radial_partial (F : ℝ → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) (D : ℝ)
    (hD : HasDerivAt F D (x 1)) :
    CoordinateCurvature.coordDeriv μ (fun y => F (y 1)) x =
      if μ = 1 then D else 0 := by
  by_cases h : μ = 1
  · subst μ
    simpa [CoordinateCurvature.coordDeriv] using hD.deriv
  · simp [CoordinateCurvature.coordDeriv, Function.update_of_ne (Ne.symm h), h]

private theorem off_diagonal_partial (S : SchwarzschildSpacetime) (x : Fin 4 → ℝ)
    (μ i j : Fin 4) (h : i ≠ j) :
    CoordinateCurvature.coordDeriv μ (fun y => S.toCoordinateMetric.g y i j) x = 0 := by
  simp [CoordinateCurvature.coordDeriv, metric_entry, h]

private theorem diagonal_connection (S : SchwarzschildSpacetime) (x : Fin 4 → ℝ)
    (i j l : Fin 4) :
    S.toCoordinateMetric.christoffel x i j l =
      (1/2) * (S.toCoordinateMetric.ginv x i i) *
        (CoordinateCurvature.coordDeriv j (fun y => S.toCoordinateMetric.g y l i) x +
         CoordinateCurvature.coordDeriv l (fun y => S.toCoordinateMetric.g y j i) x -
         CoordinateCurvature.coordDeriv i (fun y => S.toCoordinateMetric.g y j l) x) := by
  unfold CoordinateMetric.christoffel CoordinateCurvature.christoffel
  simp [inverse_entry, ite_mul, mul_assoc]

-- Only the time and radius directions of the connection enter the radial ray.
private theorem radial_connection (S : SchwarzschildSpacetime) (x : Fin 4 → ℝ)
    (D : ℝ) (hf : S.metricFn (x 1) ≠ 0)
    (hD : HasDerivAt S.metricFn D (x 1)) (i : Fin 4) :
    S.toCoordinateMetric.christoffel x i 0 0 =
        (if i = 1 then S.metricFn (x 1) * D / 2 else 0) ∧
    S.toCoordinateMetric.christoffel x i 0 1 =
        (if i = 0 then D / (2 * S.metricFn (x 1)) else 0) ∧
    S.toCoordinateMetric.christoffel x i 1 0 =
        (if i = 0 then D / (2 * S.metricFn (x 1)) else 0) ∧
    S.toCoordinateMetric.christoffel x i 1 1 =
        (if i = 1 then -D / (2 * S.metricFn (x 1)) else 0) := by
  have d₀ (μ : Fin 4) :
      CoordinateCurvature.coordDeriv μ (fun y => S.toCoordinateMetric.g y 0 0) x =
        if μ = 1 then -D else 0 := by
    change CoordinateCurvature.coordDeriv μ (fun y => -(S.metricFn (y 1))) x = _
    exact radial_partial _ x μ _ hD.neg
  have d₁ (μ : Fin 4) :
      CoordinateCurvature.coordDeriv μ (fun y => S.toCoordinateMetric.g y 1 1) x =
        if μ = 1 then -D / (S.metricFn (x 1))^2 else 0 := by
    simpa [metric_entry] using radial_partial _ x μ _ (hD.inv hf)
  fin_cases i <;>
    norm_num [diagonal_connection, inverse_entry, d₀, d₁, off_diagonal_partial] <;>
    (field_simp [hf] <;> simp)

private theorem tortoise_hasDerivAt (S : SchwarzschildSpacetime) (hM : 0 ≤ S.M)
    (r : ℝ) (hr : 2 * S.M < r) :
    HasDerivAt (fun s => s + 2 * S.M * Real.log (s - 2 * S.M)) (S.metricFn r)⁻¹ r := by
  have hn : r - 2 * S.M ≠ 0 := (sub_pos.mpr hr).ne'
  have hr₀ : r ≠ 0 := ne_of_gt (by linarith)
  have hfun : S.metricFn r = (r - 2 * S.M) / r := by
    unfold SchwarzschildSpacetime.metricFn
    field_simp [hr₀]
  have hl := (Real.hasDerivAt_log hn).comp r ((hasDerivAt_id r).sub_const (2 * S.M))
  have hcoeff : 1 + 2 * S.M * (r - 2 * S.M)⁻¹ = (S.metricFn r)⁻¹ := by
    rw [hfun, inv_div]
    field_simp [hn]
    ring
  have ht := (hasDerivAt_id r).add (hl.const_mul (2 * S.M))
  rw [mul_one, hcoeff] at ht
  apply ht.congr_of_eventuallyEq
  exact Eventually.of_forall (fun _ => rfl)

private theorem metric_pairing (S : SchwarzschildSpacetime) (x a b : Fin 4 → ℝ) :
    (∑ i, ∑ j, S.toCoordinateMetric.g x i j * a i * b j) =
      -(S.metricFn (x 1)) * a 0 * b 0 + (S.metricFn (x 1))⁻¹ * a 1 * b 1 +
        (x 1)^2 * a 2 * b 2 + ((x 1)^2 * Real.sin (x 2)^2) * a 3 * b 3 := by
  calc
    _ = ∑ i, S.toCoordinateMetric.g x i i * a i * b i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [metric_entry, ite_mul]
    _ = _ := by
      rw [Fin.sum_univ_four]
      simp (disch := decide) [metric_entry]

private theorem radial_acceleration (S : SchwarzschildSpacetime) (x : Fin 4 → ℝ)
    (D : ℝ) (hf : S.metricFn (x 1) ≠ 0)
    (hD : HasDerivAt S.metricFn D (x 1)) (i : Fin 4) :
    let K : Fin 4 → ℝ := ![(S.metricFn (x 1))⁻¹, 1, 0, 0];
    -(∑ j, ∑ l, S.toCoordinateMetric.christoffel x i j l * K j * K l) =
      if i = 0 then -D / (S.metricFn (x 1))^2 else 0 := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := radial_connection S x D hf hD i
  have hsum :
      let K : Fin 4 → ℝ := ![(S.metricFn (x 1))⁻¹, 1, 0, 0];
      (∑ j, ∑ l, S.toCoordinateMetric.christoffel x i j l * K j * K l) =
        S.toCoordinateMetric.christoffel x i 0 0 * (S.metricFn (x 1))⁻¹ * (S.metricFn (x 1))⁻¹ +
        S.toCoordinateMetric.christoffel x i 0 1 * (S.metricFn (x 1))⁻¹ +
        S.toCoordinateMetric.christoffel x i 1 0 * (S.metricFn (x 1))⁻¹ +
        S.toCoordinateMetric.christoffel x i 1 1 := by
    simp [Fin.sum_univ_four]
    ring
  dsimp only at hsum ⊢
  rw [hsum, h₀₀, h₀₁, h₁₀, h₁₁]
  fin_cases i <;> norm_num <;> field_simp [hf] <;> try ring

theorem solution (S : SchwarzschildSpacetime) (R ε t₀ θ φ : ℝ)
    (hM : 0 ≤ S.M) (hR : 0 < R) (hε : 0 < ε) (hε₁ : ε < 1)
    (hcap : 2 * S.M < ε * R) (hθ : Real.sin θ ≠ 0) :
    let r := fun s : ℝ => ε * R + s
    let u := fun v : ℝ => R * v - ε * R
    let tortoise := fun x : ℝ => x + 2 * S.M * Real.log (x - 2 * S.M)
    let x := fun s : ℝ => ![t₀ + tortoise (r s) - tortoise (ε * R), r s, θ, φ]
    let K := fun s : ℝ => ![(S.metricFn (r s))⁻¹, 1, 0, 0]
    let screen := fun a : Fin 2 → ℝ => ![0, 0, a 0, a 1]
    let g := fun z a b : Fin 4 → ℝ => ∑ i, ∑ j, S.toCoordinateMetric.g z i j * a i * b j
    (∀ v, r (u v) = R * v) ∧
    (∀ v ∈ Icc ε 1,
      let s := u v
      x s ∈ S.toCoordinateMetric.domain ∧
      0 < K s 0 ∧ S.metricFn (r s) * K s 0 = 1 ∧ K s 1 = 1 ∧
      g (x s) (K s) (K s) = 0 ∧
      ∀ i, HasDerivAt (fun w => x w i) (K s i) s ∧
        HasDerivAt (fun w => K w i)
          (-(∑ j, ∑ l, S.toCoordinateMetric.christoffel (x s) i j l * K s j * K s l)) s) ∧
    (∀ s, ∀ a b : Fin 2 → ℝ,
      g (x s) (K s) (screen a) = 0 ∧
      g (x s) (screen a) (screen b) =
        (r s)^2 * (a 0 * b 0 + Real.sin θ ^ 2 * a 1 * b 1)) ∧
    (∀ v ∈ Icc ε 1, ∀ a b : Fin 2 → ℝ,
      HasDerivAt (fun w => g (x w) (screen a) (screen b))
        (2 * r (u v) * (a 0 * b 0 + Real.sin θ ^ 2 * a 1 * b 1)) (u v) ∧
      HasDerivAt (fun w => g (x w) (screen a) (screen b) / (r w)^2) 0 (u v)) ∧
    u ε = 0 ∧ u 1 - u ε = (1 - ε) * R := by
  intro r u tortoise x K screen g
  have chart (v : ℝ) : r (u v) = R * v := by dsimp [r, u]; ring
  have above_horizon (v : ℝ) (hv : v ∈ Icc ε 1) : 2 * S.M < r (u v) := by
    rw [chart]
    exact hcap.trans_le (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hv.1 hR.le)
  have dr (s : ℝ) : HasDerivAt r 1 s := (hasDerivAt_id s).const_add (ε * R)
  have screen_pair (s : ℝ) (a b : Fin 2 → ℝ) :
      g (x s) (screen a) (screen b) =
        (r s)^2 * (a 0 * b 0 + Real.sin θ ^ 2 * a 1 * b 1) := by
    dsimp only [g]
    rw [metric_pairing]
    simp [x, screen]
    ring
  refine ⟨chart, ?_, ?_, ?_, by dsimp [u]; ring, ?_⟩
  · intro v hv
    let s := u v
    have hr : 2 * S.M < r s := above_horizon v hv
    have hrpos : 0 < r s := by linarith
    have hf : 0 < S.metricFn (r s) := by
      unfold SchwarzschildSpacetime.metricFn
      exact sub_pos.mpr ((div_lt_one hrpos).mpr hr)
    have hchart : x s ∈ S.toCoordinateMetric.domain := by
      change (r s ≠ 0) ∧ S.metricFn (r s) ≠ 0 ∧ Real.sin θ ≠ 0
      exact ⟨hrpos.ne', hf.ne', hθ⟩
    refine ⟨hchart, inv_pos.mpr hf, mul_inv_cancel₀ hf.ne', rfl, ?_, ?_⟩
    · dsimp only [g]
      rw [metric_pairing]
      simp [x, K]
      field_simp [hf.ne']
      ring
    · intro i
      have hD : HasDerivAt S.metricFn (deriv S.metricFn (r s)) (r s) := by
        apply DifferentiableAt.hasDerivAt
        unfold SchwarzschildSpacetime.metricFn
        have hm := (hasDerivAt_const (r s) (2 * S.M)).div (hasDerivAt_id (r s)) hrpos.ne'
        exact ((hasDerivAt_const (r s) (1 : ℝ)).sub hm).differentiableAt
      have dt : HasDerivAt (fun w => t₀ + tortoise (r w) - tortoise (ε * R))
          (S.metricFn (r s))⁻¹ s := by
        simpa only [tortoise, Function.comp_apply, mul_one] using
          (((tortoise_hasDerivAt S hM (r s) hr).comp s (dr s)).const_add t₀).sub_const (tortoise (ε * R))
      have dK : HasDerivAt (fun w => (S.metricFn (r w))⁻¹)
          (-(deriv S.metricFn (r s)) / (S.metricFn (r s))^2) s := by
        have hdInv := (hD.comp s (dr s)).inv hf.ne'
        rw [mul_one] at hdInv
        apply hdInv.congr_of_eventuallyEq
        exact Eventually.of_forall (fun _ => rfl)
      have act :
          -(∑ j, ∑ l, S.toCoordinateMetric.christoffel (x s) i j l * K s j * K s l) =
            if i = 0 then -(deriv S.metricFn (r s)) / (S.metricFn (r s))^2 else 0 :=
        radial_acceleration S (x s) _ hf.ne' hD i
      rw [act]
      fin_cases i
      · exact ⟨dt, dK⟩
      · exact ⟨dr s, hasDerivAt_const s 1⟩
      · exact ⟨hasDerivAt_const s θ, hasDerivAt_const s 0⟩
      · exact ⟨hasDerivAt_const s φ, hasDerivAt_const s 0⟩
  · intro s a b
    refine ⟨?_, screen_pair s a b⟩
    dsimp only [g]
    rw [metric_pairing]
    simp [x, K, screen]
  · intro v hv a b
    constructor
    · have hd := ((dr (u v)).pow 2).mul_const
          (a 0 * b 0 + Real.sin θ ^ 2 * a 1 * b 1)
      have hclock : HasDerivAt
          (fun w => (r w)^2 * (a 0 * b 0 + Real.sin θ ^ 2 * a 1 * b 1))
          (2 * r (u v) * (a 0 * b 0 + Real.sin θ ^ 2 * a 1 * b 1)) (u v) := by
        simpa using hd
      apply hclock.congr_of_eventuallyEq
      exact Eventually.of_forall (fun w => screen_pair w a b)
    have hnear : ∀ᶠ w in 𝓝 (u v), 0 < r w := by
      have hc : Continuous r := continuous_const.add continuous_id
      apply (isOpen_Ioi.preimage hc).mem_nhds
      have hr := above_horizon v hv
      change 0 < r (u v)
      linarith
    apply (hasDerivAt_const (u v) (a 0 * b 0 + Real.sin θ ^ 2 * a 1 * b 1)).congr_of_eventuallyEq
    filter_upwards [hnear] with w hw
    rw [screen_pair, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hw.ne')]
  · have optical := NullConeGravity.areal_chart_optical_transport
      (Y := Unit) ε (fun _ => R) (fun _ => hR)
      (fun _ => r) (fun _ _ => 1) (fun _ => u) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ _ => zero_lt_one)
      (fun _ _ _ => Eventually.of_forall chart)
      (fun _ w _ => (((hasDerivAt_id w).const_mul R).sub_const (ε * R)).differentiableAt)
      (fun _ w _ => dr (u w))
      (fun _ w _ => by simpa using hasDerivAt_const (u w) (1 : ℝ))
      (fun _ _ _ => by simp)
      (fun _ => continuous_const.continuousOn)
      (fun _ _ _ => le_rfl) hε.le
    simpa [mul_comm] using (optical () 1 ⟨hε₁.le, le_rfl⟩).2.2.2
