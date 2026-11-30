-- Prove2me | solution 1 for NullConeGravity.minkowski_round_cap_clock
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:34:48.375468+00:00
-- url     : https://prove2.me/submissions/2d0bb863-260f-4d67-a327-1263b13e5814

import Definitions.hex_f1.hex_fe.Def_PhyslibMinkowskiCoordinates
import Theorems.hex_c5.hex_0a.Thm_NullConeGravity_areal_chart_optical_transport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open GeneralRelativity Filter Set
open scoped BigOperators Interval Topology

private theorem inertial_pairing (x a b : Fin 4 → ℝ) :
    (∑ i, ∑ j, minkowskiCoordinateMetric.g x i j * a i * b j) =
      -(a 0 * b 0) + ∑ i : Fin 3, a i.succ * b i.succ := by
  have hzero : (finSumFinEquiv (m := 1) (n := 3)).symm (0 : Fin 4) = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd (0 : Fin 1)
  have hsucc (i : Fin 3) : (finSumFinEquiv (m := 1) (n := 3)).symm i.succ = Sum.inr i := by
    have hi : i.succ = Fin.natAdd 1 i := Fin.ext (Nat.add_comm i.val 1)
    rw [hi]
    exact finSumFinEquiv_symm_apply_natAdd i
  have h (i j : Fin 4) :
      minkowskiCoordinateMetric.g x i j =
        if i = j then (if i = 0 then -1 else 1) else 0 := by
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [minkowskiCoordinateMetric, minkowskiMetricField, minkowskiMetric4,
        minkowskiMatrix.as_diagonal, Matrix.diagonal_apply, hzero, hsucc]
    · exact (Fin.succ_ne_zero _).symm
    · split <;> norm_num
  calc
    _ = ∑ i : Fin 4, (if i = 0 then -1 else 1) * a i * b i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [h, ite_mul]
    _ = _ := by rw [Fin.sum_univ_succ]; simp

private theorem inertial_connection (x : Fin 4 → ℝ) (i j l : Fin 4) :
    minkowskiCoordinateMetric.christoffel x i j l = 0 := by
  simp [CoordinateMetric.christoffel, CoordinateCurvature.christoffel,
    CoordinateCurvature.coordDeriv, minkowskiCoordinateMetric, minkowskiMetricField]

theorem solution (R ε k : ℝ)
    (hR : 0 < R) (hε : 0 < ε) (hε₁ : ε < 1) (hk : 0 < k)
    (n : Fin 3 → ℝ) (hn : ∑ i, n i * n i = 1) :
    let ρ := fun s : ℝ => ε * R + k * s
    let u := fun v : ℝ => (R * v - ε * R) / k
    let x := fun r : ℝ => Fin.cases (r - R) (fun i => r * n i)
    let e := x 0
    let f : Fin 4 → ℝ := Fin.cases R (fun _ => 0)
    let K : Fin 4 → ℝ := Fin.cases k (fun i => k * n i)
    let g := fun z a b : Fin 4 → ℝ => ∑ i, ∑ j, minkowskiCoordinateMetric.g z i j * a i * b j
    let screen := fun (v : ℝ) (a : Fin 3 → ℝ) => Fin.cases 0 (fun i => R * v * a i)
    (∀ v ∈ Icc ε 1,
      let z := x (R * v)
      0 ≤ z 0 - e 0 ∧ g z (z - e) (z - e) = 0 ∧
        0 ≤ f 0 - z 0 ∧ g z (f - z) (f - z) = 4 * R ^ 2 * (v - 1)) ∧
    (∀ s, g (x (ρ s)) K K = 0 ∧
      ∀ i, HasDerivAt (fun w => x (ρ w) i) (K i) s ∧
        (∑ j, ∑ l, minkowskiCoordinateMetric.christoffel (x (ρ s)) i j l * K j * K l) = 0) ∧
    (∀ v (a : Fin 3 → ℝ), (∑ j, n j * a j) = 0 →
      g (x (R * v)) K (screen v a) = 0 ∧
        ∀ i, HasDerivAt
          (fun t => Fin.cases (R * v - R) (fun j => R * v * (n j + t * a j)) i)
          (screen v a i) 0) ∧
    (∀ v (a b : Fin 3 → ℝ),
      g (x (R * v)) (screen v a) (screen v b) = (R * v) ^ 2 * ∑ i, a i * b i) ∧
    (∀ v ∈ Icc ε 1, ∀ a b : Fin 3 → ℝ,
      HasDerivAt (fun w => g (x (R * w)) (screen w a) (screen w b) / (R * w) ^ 2) 0 v) ∧
    (∀ v, ρ (u v) = R * v) ∧ k * (u 1 - u ε) = (1 - ε) * R := by
  intro ρ u x e f K g screen
  -- Reduce the two null conditions to the norm of the spatial direction.
  have hn_scale (a : ℝ) : (∑ i, (a * n i) * (a * n i)) = a ^ 2 := by
    calc
      _ = ∑ i, a ^ 2 * (n i * n i) := Finset.sum_congr rfl (by intro i _; ring)
      _ = _ := by rw [← Finset.mul_sum, hn, mul_one]
  have fronts (v : ℝ) (hv : v ∈ Icc ε 1) :
      let z := x (R * v)
      0 ≤ z 0 - e 0 ∧ g z (z - e) (z - e) = 0 ∧
        0 ≤ f 0 - z 0 ∧ g z (f - z) (f - z) = 4 * R ^ 2 * (v - 1) := by
    let z := x (R * v)
    have hv₀ : 0 ≤ v := hε.le.trans hv.1
    have hvR : R * v ≤ R := mul_le_of_le_one_right hR.le hv.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 ≤ R * v - R - (0 - R)
      linarith [mul_nonneg hR.le hv₀]
    · dsimp only [g]
      rw [inertial_pairing]
      change -((R * v - R - (0 - R)) * (R * v - R - (0 - R))) +
          ∑ i, (R * v * n i - 0 * n i) * (R * v * n i - 0 * n i) = 0
      simp only [zero_mul, sub_zero]
      rw [hn_scale]
      ring
    · change 0 ≤ R - (R * v - R)
      linarith
    · dsimp only [g]
      rw [inertial_pairing]
      change -((R - (R * v - R)) * (R - (R * v - R))) +
          ∑ i, (0 - R * v * n i) * (0 - R * v * n i) = _
      simp only [zero_sub, neg_mul_neg]
      rw [hn_scale]
      ring
  -- The affine tangent is null and parallel in the imported inertial metric.
  have geodesic (s : ℝ) : g (x (ρ s)) K K = 0 ∧
      ∀ i, HasDerivAt (fun w => x (ρ w) i) (K i) s ∧
        (∑ j, ∑ l, minkowskiCoordinateMetric.christoffel (x (ρ s)) i j l * K j * K l) = 0 := by
    refine ⟨?_, ?_⟩
    · dsimp only [g]
      rw [inertial_pairing]
      change -(k * k) + ∑ i, (k * n i) * (k * n i) = 0
      rw [hn_scale]
      ring
    · intro i
      refine ⟨?_, by simp [inertial_connection]⟩
      have hs : HasDerivAt ρ k s := by
        simpa [ρ] using ((hasDerivAt_id s).const_mul k).const_add (ε * R)
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hs.sub_const R
      · exact hs.mul_const (n j)
  -- Angular variations tangent to the round sphere give the null screen.
  have screen_tangent (v : ℝ) (a : Fin 3 → ℝ) (ha : (∑ j, n j * a j) = 0) :
      g (x (R * v)) K (screen v a) = 0 ∧
        ∀ i, HasDerivAt
          (fun t => Fin.cases (R * v - R) (fun j => R * v * (n j + t * a j)) i)
          (screen v a i) 0 := by
    constructor
    · dsimp only [g]
      rw [inertial_pairing]
      change -(k * 0) + ∑ i, (k * n i) * (R * v * a i) = 0
      simp only [mul_zero, neg_zero, zero_add]
      calc
        _ = ∑ i, (k * (R * v)) * (n i * a i) := Finset.sum_congr rfl (by intro i _; ring)
        _ = 0 := by rw [← Finset.mul_sum, ha, mul_zero]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hasDerivAt_const 0 (R * v - R)
      · simpa only [screen, Fin.cases_succ, one_mul, id_eq] using
          (((hasDerivAt_id (0 : ℝ)).mul_const (a j)).const_add (n j)).const_mul (R * v)
  have screen_metric (v : ℝ) (a b : Fin 3 → ℝ) :
      g (x (R * v)) (screen v a) (screen v b) = (R * v) ^ 2 * ∑ i, a i * b i := by
    dsimp only [g]
    rw [inertial_pairing]
    change -(0 * 0) + ∑ i, (R * v * a i) * (R * v * b i) = _
    simp only [zero_mul, neg_zero, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl (by intro i _; ring)
  -- The normalized screen metric is constant along each generator.
  have conformal_deriv (v : ℝ) (hv : v ∈ Icc ε 1) (a b : Fin 3 → ℝ) :
      HasDerivAt (fun w => g (x (R * w)) (screen w a) (screen w b) / (R * w) ^ 2) 0 v := by
    apply (hasDerivAt_const v (∑ i, a i * b i)).congr_of_eventuallyEq
    have hv₀ : 0 < v := hε.trans_le hv.1
    filter_upwards [(isOpen_Ioi.mem_nhds hv₀ : Ioi (0 : ℝ) ∈ 𝓝 v)] with w hw
    have hne : (R * w) ^ 2 ≠ 0 := pow_ne_zero _ (mul_pos hR hw).ne'
    rw [screen_metric, mul_comm, mul_div_cancel_right₀ _ hne]
  -- Apply the general transport theorem to the affine radius and constant screen.
  have radius_chart (v : ℝ) : ρ (u v) = R * v := by
    dsimp [ρ, u]
    field_simp [hk.ne']
    ring
  refine ⟨fronts, geodesic, screen_tangent, screen_metric, conformal_deriv, radius_chart, ?_⟩
  have clock_chart (v : ℝ) : DifferentiableAt ℝ u v := by
    exact (((hasDerivAt_id v).const_mul R).sub_const (ε * R)).div_const k |>.differentiableAt
  have radius_slope (s : ℝ) : HasDerivAt ρ k s := by
    simpa [ρ] using ((hasDerivAt_id s).const_mul k).const_add (ε * R)
  have optical := NullConeGravity.areal_chart_optical_transport
    (Y := Unit) ε (fun _ => R) (fun _ => hR)
    (fun _ => ρ) (fun _ _ => k) (fun _ => u) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ => hk)
    (fun _ v _ => Filter.Eventually.of_forall radius_chart)
    (fun _ v _ => clock_chart v)
    (fun _ v _ => radius_slope (u v))
    (fun _ v _ => by simpa using hasDerivAt_const (u v) k)
    (fun _ _ _ => by simp)
    (fun _ => continuous_const.continuousOn)
    (fun _ _ _ => le_rfl) hε.le
  have edge := (optical () 1 ⟨hε₁.le, le_rfl⟩).2.2.2
  simpa [mul_comm] using edge
