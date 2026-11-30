-- Prove2me | solution 1 for NullConeGravity.schwarzschild_conical_curvature_factor
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T08:09:29.669727+00:00
-- url     : https://prove2.me/submissions/523e317b-d84d-4da1-9048-1c226b2c783d

import Definitions.hex_2c.hex_77.Def_Atlas_Schwarzschild_Defs
import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Theorems.hex_c1.hex_b2.Thm_NullConeGravity_schwarzschild_marginal_cut_expansions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ExactVacuumAtlas ExactVacuumAtlas.Schwarzschild GeneralRelativity Filter Set
open scoped BigOperators Interval Topology

noncomputable section

private abbrev efMetric (M : ℝ) (x : Pt 4) (i j : Fin 4) : ℝ := gEF M 1 i j x
private abbrev efInverse (M : ℝ) (x : Pt 4) (i j : Fin 4) : ℝ := giEF M 1 i j x
private abbrev efΓ (M : ℝ) := CoordinateCurvature.christoffel (efMetric M) (efInverse M)
private abbrev lapse (M r : ℝ) := 1 - 2 * M / r
private abbrev angle (i : Fin 2) : Fin 4 := i.natAdd 2
private abbrev radialNull : Pt 4 := ![0, -1, 0, 0]
private abbrev outwardNull (M r : ℝ) : Pt 4 := ![1, lapse M r / 2, 0, 0]

private theorem coord_const {n : ℕ} (x : Pt n) (i : Fin n) (a : ℝ) :
    CoordinateCurvature.coordDeriv i (fun _ => a) x = 0 := by
  simp [CoordinateCurvature.coordDeriv]

private theorem coord_component {n : ℕ} (x : Pt n) (i j : Fin n) (F : ℝ → ℝ) :
    CoordinateCurvature.coordDeriv i (fun y => F (y j)) x =
      if i = j then deriv F (x j) else 0 := by
  by_cases h : i = j
  · subst i
    simp [CoordinateCurvature.coordDeriv]
  · simp [CoordinateCurvature.coordDeriv, Function.update_of_ne (Ne.symm h), h]

private theorem ef_d00 (M : ℝ) (x : Pt 4) (hr : 0 < x 1) :
    CoordinateCurvature.coordDeriv 1 (fun y => efMetric M y 0 0) x =
      -(2 * M) / (x 1)^2 := by
  change CoordinateCurvature.coordDeriv (1 : Fin 4) (fun y => -(1 - 2 * M / y 1)) x = _
  rw [coord_component x 1 1 (fun r => -(1 - 2 * M / r)), if_pos rfl]
  have hm := (hasDerivAt_const (x 1) (2 * M)).div (hasDerivAt_id (x 1)) hr.ne'
  have hf := ((hasDerivAt_const (x 1) (1 : ℝ)).sub hm).neg
  simpa [neg_div] using hf.deriv

private theorem ef_radial_row (M : ℝ) (j : Fin 4) (x : Pt 4) :
    efMetric M x 1 j = if j = 0 then 1 else 0 := by
  fin_cases j <;> rfl

private theorem ef_inverse_time (M : ℝ) (i : Fin 4) (x : Pt 4) :
    efInverse M x i 0 = if i = 1 then 1 else 0 := by
  fin_cases i <;> rfl

private theorem ef_time_row_deriv (M : ℝ) (j : Fin 4) (x : Pt 4) (hr : 0 < x 1) :
    CoordinateCurvature.coordDeriv 1 (fun y => efMetric M y 0 j) x =
      if j = 0 then -(2 * M) / (x 1)^2 else 0 := by
  fin_cases j
  · exact ef_d00 M x hr
  · exact coord_const x 1 1
  · exact coord_const x 1 0
  · exact coord_const x 1 0

private theorem ef_gamma_rr (M : ℝ) (x : Pt 4) (i : Fin 4) :
    efΓ M x i 1 1 = 0 := by
  have h (j : Fin 4) :
      CoordinateCurvature.coordDeriv (1 : Fin 4) (fun y => efMetric M y 1 j) x = 0 := by
    simp_rw [ef_radial_row]
    exact coord_const x 1 _
  have h0 (j : Fin 4) :
      CoordinateCurvature.coordDeriv j (fun y => efMetric M y 1 1) x = 0 :=
    coord_const x j 0
  unfold efΓ CoordinateCurvature.christoffel
  simp [h, h0]

private theorem ef_gamma_vr (M : ℝ) (x : Pt 4) (i : Fin 4) (hr : 0 < x 1) :
    efΓ M x i 0 1 = if i = 1 then -M / (x 1)^2 else 0 := by
  have hv (j : Fin 4) :
      CoordinateCurvature.coordDeriv (0 : Fin 4) (fun y => efMetric M y 1 j) x = 0 := by
    simp_rw [ef_radial_row]
    exact coord_const x 0 _
  have h01 (j : Fin 4) :
      CoordinateCurvature.coordDeriv j (fun y => efMetric M y 0 1) x = 0 :=
    coord_const x j 1
  unfold efΓ CoordinateCurvature.christoffel
  rw [Fin.sum_univ_four]
  simp only [hv, h01, ef_time_row_deriv M _ x hr, zero_add, sub_zero]
  simp only [Fin.isValue, ↓reduceIte, mul_zero, add_zero, ef_inverse_time]
  split <;> simp_all
  ring

private theorem ef_gamma_vr_deriv (M : ℝ) (x : Pt 4) (i : Fin 4) (hr : 0 < x 1) :
    CoordinateCurvature.coordDeriv 1 (fun y => efΓ M y i 0 1) x =
      if i = 1 then 2 * M / (x 1)^3 else 0 := by
  have hnear : ∀ᶠ w in 𝓝 (x 1), 0 < w := Ioi_mem_nhds hr
  have hFormula : (fun w => efΓ M (Function.update x 1 w) i 0 1) =ᶠ[𝓝 (x 1)]
      (fun w => if i = 1 then -M / w^2 else 0) := by
    filter_upwards [hnear] with w hw
    simpa only [Function.update_self] using ef_gamma_vr M (Function.update x 1 w) i
      (by simpa only [Function.update_self] using hw)
  have hR :
      HasDerivAt (fun w => -M / w^2) (2 * M / (x 1)^3) (x 1) := by
    have h := (hasDerivAt_const (x 1) (-M)).div ((hasDerivAt_id (x 1)).pow 2)
      (pow_ne_zero _ hr.ne')
    change HasDerivAt (fun w => -M / w^2)
      ((0 * (x 1)^2 - (-M) * ((2 : ℝ) * (x 1)^(2 - 1 : ℕ) * 1)) / ((x 1)^2)^2) (x 1) at h
    have hd : (0 * (x 1)^2 - (-M) * ((2 : ℝ) * (x 1)^(2 - 1 : ℕ) * 1)) / ((x 1)^2)^2 =
        (2 * M) / (x 1)^3 := by
      norm_num
      field_simp [hr.ne']
    rwa [hd] at h
  have hD : HasDerivAt (fun w => if i = 1 then -M / w^2 else 0)
      (if i = 1 then 2 * M / (x 1)^3 else 0) (x 1) := by
    split <;> rename_i hi
    · simpa only [hi, if_true] using hR
    · simpa only [hi, if_false] using hasDerivAt_const (x 1) (0 : ℝ)
  exact (hD.congr_of_eventuallyEq hFormula).deriv

private theorem ef_riemann_rvr (M : ℝ) (x : Pt 4) (i : Fin 4) (hr : 0 < x 1) :
    CoordinateCurvature.riemann (efMetric M) (efInverse M) x i 1 0 1 =
      if i = 1 then -(2 * M) / (x 1)^3 else 0 := by
  have h0 : CoordinateCurvature.coordDeriv (0 : Fin 4) (fun y => efΓ M y i 1 1) x = 0 := by
    simp_rw [ef_gamma_rr]
    exact coord_const x 0 0
  unfold CoordinateCurvature.riemann
  rw [h0, ef_gamma_vr_deriv M x i hr]
  have hsum (j : Fin 4) :
      efΓ M x i 0 j * efΓ M x j 1 1 - efΓ M x i 1 j * efΓ M x j 0 1 = 0 := by
    rw [ef_gamma_rr, ef_gamma_vr M x j hr]
    by_cases hj : j = 1
    · subst j
      rw [ef_gamma_rr M x i]
      simp
    · simp [hj]
  simp_rw [hsum]
  split <;> simp [neg_div]


private theorem riemann_repeated_direction {n : ℕ}
    (g gi : Pt n → Fin n → Fin n → ℝ) (x : Pt n) (i j k : Fin n) :
    CoordinateCurvature.riemann g gi x i j k k = 0 := by
  simp [CoordinateCurvature.riemann]

private def roundMetric (r : ℝ) (z : Pt 2) : Fin 2 → Fin 2 → ℝ
  | 0, 0 => r^2
  | 1, 1 => r^2 * Real.sin (z 0)^2
  | _, _ => 0

private def roundInverse (r : ℝ) (z : Pt 2) : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 1 / r^2
  | 1, 1 => 1 / (r^2 * Real.sin (z 0)^2)
  | _, _ => 0

private def roundConnection (z : Pt 2) : Fin 2 → Fin 2 → Fin 2 → ℝ
  | 0, 1, 1 => -(Real.sin (z 0) * Real.cos (z 0))
  | 1, 0, 1 | 1, 1, 0 => Real.cos (z 0) / Real.sin (z 0)
  | _, _, _ => 0

private theorem round_azimuth_deriv (r : ℝ) (z : Pt 2) (i : Fin 2) :
    CoordinateCurvature.coordDeriv i (fun y : Pt 2 => r^2 * Real.sin (y 0)^2) z =
      if i = 0 then 2 * r^2 * Real.sin (z 0) * Real.cos (z 0) else 0 := by
  rw [coord_component z i 0 (fun θ => r^2 * Real.sin θ ^ 2)]
  have hh := ((Real.hasDerivAt_sin (z 0)).pow 2).const_mul (r^2)
  have hd : deriv (fun θ => r^2 * Real.sin θ^2) (z 0) =
      2 * r^2 * Real.sin (z 0) * Real.cos (z 0) := by
    simpa [Pi.pow_apply, mul_assoc, mul_left_comm, mul_comm] using hh.deriv
  rw [hd]

private theorem round_christoffel (r : ℝ) (hr : 0 < r) (z : Pt 2) (i j k : Fin 2) :
    CoordinateCurvature.christoffel (roundMetric r) (roundInverse r) z i j k =
      roundConnection z i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [CoordinateCurvature.christoffel, Fin.sum_univ_two, roundInverse, roundConnection,
      round_azimuth_deriv, roundMetric, coord_const] <;>
    by_cases hs : Real.sin (z 0) = 0 <;>
    simp [hs] <;>
    field_simp [hr.ne', hs]

private theorem round_meridian_ricci (r : ℝ) (hr : 0 < r) (z : Pt 2)
    (hs : Real.sin (z 0) ≠ 0) :
    CoordinateCurvature.ricciTensor (roundMetric r) (roundInverse r) z 0 0 = 1 := by
  have hd : deriv (fun θ => Real.cos θ / Real.sin θ) (z 0) =
      (-(Real.sin (z 0)) * Real.sin (z 0) - Real.cos (z 0) * Real.cos (z 0)) /
        Real.sin (z 0)^2 :=
    ((Real.hasDerivAt_cos (z 0)).div (Real.hasDerivAt_sin (z 0)) hs).deriv
  unfold CoordinateCurvature.ricciTensor
  rw [Fin.sum_univ_two, riemann_repeated_direction, zero_add]
  unfold CoordinateCurvature.riemann
  simp_rw [round_christoffel r hr]
  norm_num [roundConnection, Fin.sum_univ_two, coord_const, coord_component z 0 0
    (fun θ => Real.cos θ / Real.sin θ), hd]
  field_simp [hs]
  nlinarith [Real.sin_sq_add_cos_sq (z 0)]

private theorem round_azimuth_ricci (r : ℝ) (hr : 0 < r) (z : Pt 2)
    (hs : Real.sin (z 0) ≠ 0) :
    CoordinateCurvature.ricciTensor (roundMetric r) (roundInverse r) z 1 1 =
      Real.sin (z 0)^2 := by
  have hd : deriv (fun θ => -(Real.sin θ * Real.cos θ)) (z 0) =
      -(Real.cos (z 0) * Real.cos (z 0) + Real.sin (z 0) * -(Real.sin (z 0))) :=
    (((Real.hasDerivAt_sin (z 0)).mul (Real.hasDerivAt_cos (z 0))).neg).deriv
  unfold CoordinateCurvature.ricciTensor
  rw [Fin.sum_univ_two, riemann_repeated_direction, add_zero]
  unfold CoordinateCurvature.riemann
  simp_rw [round_christoffel r hr]
  norm_num [roundConnection, Fin.sum_univ_two, coord_const, coord_component z 0 0
    (fun θ => -(Real.sin θ * Real.cos θ)), coord_component z 1 0
    (fun θ => Real.cos θ / Real.sin θ), hd]
  field_simp [hs]
  ring

private theorem round_scalar (r : ℝ) (hr : 0 < r) (z : Pt 2)
    (hs : Real.sin (z 0) ≠ 0) :
    CoordinateCurvature.ricciScalar (roundMetric r) (roundInverse r) z = 2 / r^2 := by
  simp only [CoordinateCurvature.ricciScalar, Fin.sum_univ_two, roundInverse,
    zero_mul, zero_add, add_zero, round_meridian_ricci r hr z hs, round_azimuth_ricci r hr z hs]
  field_simp [hr.ne', hs]
  ring


private abbrev angularPoint (x : Pt 4) : Pt 2 := ![x 2, x 3]

private theorem ef_angular_v_deriv (M : ℝ) (x : Pt 4) (i j : Fin 2) :
    CoordinateCurvature.coordDeriv 0 (fun y => efMetric M y (angle i) (angle j)) x = 0 := by
  fin_cases i <;> fin_cases j
  · change CoordinateCurvature.coordDeriv 0 (fun y : Pt 4 => y 1 ^ 2) x = _
    rw [coord_component x 0 1 (fun r => r^2), if_neg (by decide : (0 : Fin 4) ≠ 1)]
  · exact coord_const x 0 0
  · exact coord_const x 0 0
  · change CoordinateCurvature.coordDeriv 0
        (fun y : Pt 4 => y 1^2 * Real.sin (y 2)^2) x = _
    simp [CoordinateCurvature.coordDeriv]

private theorem ef_angular_r_deriv (M : ℝ) (x : Pt 4) (i j : Fin 2) (hr : 0 < x 1) :
    CoordinateCurvature.coordDeriv 1 (fun y => efMetric M y (angle i) (angle j)) x =
      2 * (roundMetric (x 1) (angularPoint x) i j) / x 1 := by
  have h : HasDerivAt (fun r : ℝ => r^2) (2 * x 1) (x 1) := by
    have hd := hasDerivAt_pow 2 (x 1)
    norm_num at hd
    exact hd
  fin_cases i <;> fin_cases j
  · change CoordinateCurvature.coordDeriv 1 (fun y : Pt 4 => y 1^2) x = 2 * (x 1)^2 / x 1
    rw [coord_component x 1 1 (fun r => r^2), if_pos rfl, h.deriv]
    field_simp [hr.ne']
  · change CoordinateCurvature.coordDeriv 1 (fun _ : Pt 4 => 0) x = 2 * 0 / x 1
    simp [coord_const]
  · change CoordinateCurvature.coordDeriv 1 (fun _ : Pt 4 => 0) x = 2 * 0 / x 1
    simp [coord_const]
  · change CoordinateCurvature.coordDeriv 1 (fun y : Pt 4 => y 1^2 * Real.sin (y 2)^2) x =
        2 * ((x 1)^2 * Real.sin (x 2)^2) / x 1
    unfold CoordinateCurvature.coordDeriv
    simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
    rw [(h.mul_const (Real.sin (x 2)^2)).deriv]
    field_simp [hr.ne']

private theorem ef_angular_connection (M : ℝ) (x : Pt 4) (a b : Fin 2) (hr : 0 < x 1) :
    efΓ M x 0 (angle a) (angle b) = -(roundMetric (x 1) (angularPoint x) a b) / x 1 ∧
    efΓ M x 1 (angle a) (angle b) =
      -(lapse M (x 1)) * (roundMetric (x 1) (angularPoint x) a b) / x 1 := by
  have ht (i j : Fin 2) :
      CoordinateCurvature.coordDeriv (angle i) (fun y => efMetric M y (angle j) 0) x = 0 := by
    fin_cases j <;> exact coord_const x (angle i) 0
  have hs (i j : Fin 2) :
      CoordinateCurvature.coordDeriv (angle i) (fun y => efMetric M y (angle j) 1) x = 0 := by
    fin_cases j <;> exact coord_const x (angle i) 0
  constructor <;> unfold efΓ CoordinateCurvature.christoffel <;> rw [Fin.sum_univ_four]
  · change (1 / 2 : ℝ) * (0 * _ + 1 * _ + 0 * _ + 0 * _) = _
    simp only [zero_mul, zero_add, one_mul, add_zero, hs, zero_sub,
      ef_angular_r_deriv M x a b hr]
    ring
  · change (1 / 2 : ℝ) * (1 * _ + lapse M (x 1) * _ + 0 * _ + 0 * _) = _
    simp only [zero_mul, one_mul, add_zero, ht, hs, zero_add, sub_zero, zero_sub,
      ef_angular_v_deriv M x a b, ef_angular_r_deriv M x a b hr]
    ring

private abbrev secondForm (M : ℝ) (x : Pt 4) (k : Pt 4) (a b : Fin 2) : ℝ :=
  -(∑ i, ∑ j, efMetric M x i j * k i * efΓ M x j (angle a) (angle b))

private theorem ef_second_forms (M : ℝ) (x : Pt 4) (a b : Fin 2) (hr : 0 < x 1) :
    secondForm M x (outwardNull M (x 1)) a b =
      (lapse M (x 1) / (2 * x 1)) * roundMetric (x 1) (angularPoint x) a b ∧
    secondForm M x radialNull a b = (-1 / x 1) * roundMetric (x 1) (angularPoint x) a b := by
  obtain ⟨h0, h1⟩ := ef_angular_connection M x a b hr
  have angle_eq (i : Fin 2) : i.addNat 2 = angle i := by
    fin_cases i <;> rfl
  have h0' : efΓ M x 0 (a.addNat 2) (b.addNat 2) =
      -(roundMetric (x 1) (angularPoint x) a b) / x 1 := by
    rw [angle_eq a, angle_eq b, h0]
  have h1' : efΓ M x 1 (a.addNat 2) (b.addNat 2) =
      -(lapse M (x 1)) * roundMetric (x 1) (angularPoint x) a b / x 1 := by
    rw [angle_eq a, angle_eq b, h1]
  constructor <;> unfold secondForm <;>
    simp [Fin.sum_univ_four, outwardNull, radialNull, efMetric, gEF] <;>
    simp only [h0', h1'] <;> ring

private def efLower (M : ℝ) (x : Pt 4) (a b c d : Fin 4) : ℝ :=
  ∑ i, efMetric M x a i * CoordinateCurvature.riemann (efMetric M) (efInverse M) x i b c d

private theorem ef_lower_rvr (M : ℝ) (x : Pt 4) (a : Fin 4) (hr : 0 < x 1) :
    efLower M x a 1 0 1 = if a = 0 then -(2 * M) / (x 1)^3 else 0 := by
  have h : efMetric M x a 1 = if a = 0 then 1 else 0 := by
    fin_cases a <;> rfl
  unfold efLower
  simp [ef_riemann_rvr M x _ hr, h]

private theorem ef_lower_last_same (M : ℝ) (x : Pt 4) (a b c : Fin 4) :
    efLower M x a b c c = 0 := by
  simp [efLower, riemann_repeated_direction]

private theorem sum_inward (F : Fin 4 → ℝ) : (∑ i, radialNull i * F i) = -F 1 := by
  simp [Fin.sum_univ_four, radialNull]

private abbrev nullCurvature (M : ℝ) (x : Pt 4) : ℝ :=
  ∑ a, ∑ c, outwardNull M (x 1) a * outwardNull M (x 1) c *
    (∑ b, radialNull b * (∑ d, radialNull d * efLower M x a b c d))

private theorem ef_null_curvature (M : ℝ) (x : Pt 4) (hr : 0 < x 1) :
    nullCurvature M x = -(2 * M) / (x 1)^3 := by
  unfold nullCurvature
  simp_rw [sum_inward, neg_neg]
  simp [Fin.sum_univ_four, outwardNull, ef_lower_rvr M x _ hr, ef_lower_last_same]


private theorem round_inverse_mul (r : ℝ) (hr : 0 < r) (z : Pt 2)
    (hs : Real.sin (z 0) ≠ 0) (a b : Fin 2) :
    (∑ c, roundInverse r z a c * roundMetric r z c b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_two, roundInverse, roundMetric, hr.ne', hs]
  field_simp [hr.ne', hs]

private theorem round_area_density (r : ℝ) (z : Pt 2) (hs : 0 ≤ Real.sin (z 0)) :
    Real.sqrt (Matrix.det (Matrix.of (roundMetric r z))) = r^2 * Real.sin (z 0) := by
  have hdet : Matrix.det (Matrix.of (roundMetric r z)) = (r^2 * Real.sin (z 0))^2 := by
    simp [Matrix.det_fin_two, roundMetric]
    ring
  rw [hdet, Real.sqrt_sq (mul_nonneg (sq_nonneg r) hs)]

private theorem round_trace_scale (r C : ℝ) (hr : 0 < r) (z : Pt 2)
    (hs : Real.sin (z 0) ≠ 0) :
    (∑ a, ∑ b, roundInverse r z a b * (C * roundMetric r z a b)) = 2 * C := by
  simp [Fin.sum_univ_two, roundInverse, roundMetric]
  field_simp [hr.ne', hs]
  ring

private theorem round_second_pair (r C D : ℝ) (hr : 0 < r) (z : Pt 2)
    (hs : Real.sin (z 0) ≠ 0) :
    (∑ a, ∑ b, ∑ c, ∑ d, roundInverse r z a c * roundInverse r z b d *
      (C * roundMetric r z a b) * (D * roundMetric r z c d)) = 2 * C * D := by
  simp [Fin.sum_univ_two, roundInverse, roundMetric]
  field_simp [hr.ne', hs]
  ring

private theorem angular_integral (w : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..2 * Real.pi, w * Real.sin θ) =
      (4 * Real.pi) * w := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc]
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
  ring

/-- The null-normal conical curvature factor in the regular ingoing Schwarzschild
chart, with its round sphere area and curvature integrals. -/
theorem solution (M : ℝ) (hM : 0 < M) :
    let R := 2 * M
    (∀ x ∈ domEF,
      let r := x 1
      let s : Pt 2 := ![x 2, x 3]
      let aidx := fun i : Fin 2 => i.natAdd 2
      let lift := fun y : Pt 2 => ![x 0, r, y 0, y 1]
      let g := fun y i j => gEF M 1 i j y
      let gi := fun y i j => giEF M 1 i j y
      let q := fun y i j => g (lift y) (aidx i) (aidx j)
      let qi := fun y i j => gi (lift y) (aidx i) (aidx j)
      let ell : Pt 4 := ![1, (1 - 2 * M / r) / 2, 0, 0]
      let inward : Pt 4 := ![0, -1, 0, 0]
      let pair := fun k h : Pt 4 => ∑ i, ∑ j, g x i j * k i * h j
      let K := fun (k : Pt 4) a b =>
        -(∑ i, ∑ j, g x i j * k i *
          CoordinateCurvature.christoffel g gi x j (aidx a) (aidx b))
      let expansion := fun k => ∑ a, ∑ b, qi s a b * K k a b
      let mixed := ∑ a, ∑ b, ∑ c, ∑ d, qi s a c * qi s b d * K ell a b * K inward c d
      let lowered := fun a b c d =>
        ∑ i, g x a i * CoordinateCurvature.riemann g gi x i b c d
      let normalR := ∑ a, ∑ c, ell a * ell c *
        (∑ b, inward b * (∑ d, inward d * lowered a b c d))
      let scalar := CoordinateCurvature.ricciScalar q qi s
      (pair ell ell = 0 ∧ pair inward inward = 0 ∧ pair ell inward = -1) ∧
      (∀ a b, (∑ c, qi s a c * q s c b) = if a = b then 1 else 0) ∧
      (∀ a b, K ell a b = ((1 - 2 * M / r) / (2 * r)) * q s a b ∧
        K inward a b = (-1 / r) * q s a b) ∧
      (expansion ell = (1 - 2 * M / r) / r ∧ expansion inward = -2 / r) ∧
      scalar = 2 / r^2 ∧
      Real.sqrt (Matrix.det (Matrix.of (q s))) = r^2 * Real.sin (x 2) ∧
      normalR = -(2 * M) / r^3 ∧
      2 * mixed - 2 * normalR = scalar + 2 * expansion ell * expansion inward ∧
      (r = R → (∀ a b, K ell a b = 0) ∧ normalR = -1 / r^2 ∧
        2 * mixed - 2 * normalR = scalar)) ∧
    (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..2 * Real.pi, R^2 * Real.sin θ) =
      (4 * Real.pi) * R^2 ∧
    (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..2 * Real.pi,
      (2 / R^2) * (R^2 * Real.sin θ)) = 8 * Real.pi := by
  intro R
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨?_, angular_integral (R^2), ?_⟩
  · intro x hx r s aidx lift g gi q qi ell inward pair K expansion mixed lowered normalR scalar
    have hr : 0 < r := hx.1
    have hs : 0 < Real.sin (s 0) := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
    have hq : q = roundMetric r := by
      funext y a b
      fin_cases a <;> fin_cases b <;> rfl
    have hqi : qi = roundInverse r := by
      funext y a b
      fin_cases a <;> fin_cases b <;> rfl
    have hvec : (![x 0, r, x 2, x 3] : Pt 4) = x := by
      funext i
      fin_cases i <;> rfl
    have hPair : pair ell ell = 0 ∧ pair inward inward = 0 ∧ pair ell inward = -1 := by
      have accepted := NullConeGravity.schwarzschild_marginal_cut_expansions M (x 0) (x 2) (x 3)
        hM hx.2.1 hx.2.2
      have h := (accepted.1 r hr).2.1
      change
        ((∑ i, ∑ j, gEF M 1 i j ![x 0, r, x 2, x 3] * ell i * ell j) = 0 ∧
         (∑ i, ∑ j, gEF M 1 i j ![x 0, r, x 2, x 3] * inward i * inward j) = 0 ∧
         (∑ i, ∑ j, gEF M 1 i j ![x 0, r, x 2, x 3] * ell i * inward j) = -1) at h
      rwa [hvec] at h
    have hForms (a b : Fin 2) :
        K ell a b = (lapse M r / (2 * r)) * roundMetric r s a b ∧
        K inward a b = (-1 / r) * roundMetric r s a b :=
      ef_second_forms M x a b hr
    have hE : expansion ell = lapse M r / r := by
      dsimp only [expansion]
      simp_rw [hqi, fun a b => (hForms a b).1]
      rw [round_trace_scale r _ hr s hs.ne']
      ring
    have hN : expansion inward = -2 / r := by
      dsimp only [expansion]
      simp_rw [hqi, fun a b => (hForms a b).2]
      rw [round_trace_scale r _ hr s hs.ne']
      ring
    have hS : scalar = 2 / r^2 := by
      dsimp only [scalar]
      rw [hq, hqi]
      exact round_scalar r hr s hs.ne'
    have hMixed : mixed = 2 * (lapse M r / (2 * r)) * (-1 / r) := by
      dsimp only [mixed]
      simp_rw [hqi, fun a b => (hForms a b).1, fun c d => (hForms c d).2]
      exact round_second_pair r _ _ hr s hs.ne'
    have hNormal : normalR = -(2 * M) / r^3 := ef_null_curvature M x hr
    have hGauss : 2 * mixed - 2 * normalR = scalar + 2 * expansion ell * expansion inward := by
      rw [hMixed, hNormal, hS, hE, hN]
      dsimp only [lapse]
      field_simp [hr.ne']
      ring
    refine ⟨hPair, ?_, ?_, ⟨hE, hN⟩, hS, ?_, hNormal, hGauss, ?_⟩
    · intro a b
      rw [hq, hqi]
      exact round_inverse_mul r hr s hs.ne' a b
    · intro a b
      rw [hq]
      exact hForms a b
    · rw [hq]
      exact round_area_density r s hs.le
    · intro hAt
      have hRadius : 2 * M = r := hAt.symm
      have hf : lapse M r = 0 := by
        change 1 - 2 * M / r = 0
        rw [hRadius, div_self hr.ne', sub_self]
      refine ⟨?_, ?_, ?_⟩
      · intro a b
        rw [(hForms a b).1, hf, zero_div, zero_mul]
      · rw [hNormal, hRadius]
        field_simp [hr.ne']
      · rw [hGauss, hE, hf, zero_div, mul_zero, zero_mul, add_zero]
  · have hh (θ : ℝ) : 2 / R^2 * (R^2 * Real.sin θ) = 2 * Real.sin θ := by
      field_simp [hR.ne']
    simp_rw [hh]
    rw [angular_integral]
    ring

#print axioms solution

