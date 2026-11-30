-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.eq_19_scalar_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:52:55.590829+00:00
-- url     : https://prove2.me/submissions/eac423d8-e82a-4d06-8c18-b86985151bb3

import Mathlib
import Definitions.hex_70.hex_4c.Def_STOC2027BoolCSP_Approximation_WSC_Tilt
import Definitions.hex_aa.hex_36.Def_STOC2027BoolCSP_Approximation_Gaussian

open MeasureTheory ProbabilityTheory WeakSimplex

namespace Eq19

lemma cdf_eq_normalCDF (z : ℝ) : cdf (gaussianReal 0 1) z = normalCDF z := by
  have h := normalCDF_eq_measure_Iic z
  rw [cdf_eq_real, measureReal_def, ← h, ENNReal.toReal_ofReal (normalCDF_pos z).le]

lemma phi_eq (z : ℝ) : STOC2027BoolCSP.Approximation.phi z = normalPDF z := rfl

lemma normalPDF_eq (x : ℝ) :
    normalPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [normalPDF, gaussianPDFReal]

lemma normalCDF_zero : normalCDF 0 = 1 / 2 := by
  have hsymm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := (0:ℝ)) (v := 1))
  have h1 : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ici 0) := by
    conv_lhs => rw [← hsymm]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1; ext x; simp
  have : NullSingletonClass (gaussianReal (0:ℝ) 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h2 : (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Ioi 0) :=
    measureReal_congr Ioi_ae_eq_Ici.symm
  have h3 : (gaussianReal 0 1).real (Set.Ioi (0:ℝ)) = 1 - (gaussianReal 0 1).real (Set.Iic 0) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have h4 : normalCDF 0 = (gaussianReal 0 1).real (Set.Iic 0) := by
    rw [← cdf_eq_normalCDF, cdf_eq_real]
  rw [h4]; linarith

lemma normalPDF_zero : normalPDF 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [normalPDF_eq]; simp

lemma sqrt_two_pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)

lemma r_zero : r 0 = 2 / Real.sqrt (2 * Real.pi) := by
  rw [r, normalPDF_zero, normalCDF_zero]; field_simp

lemma pi_r_zero_sq : Real.pi * r 0 ^ 2 = 2 := by
  rw [r_zero, div_pow, Real.sq_sqrt (by positivity)]
  field_simp

lemma H_zero : H 0 = r 0 := by simp [H]

lemma rH_lt_one (z : ℝ) : r z * H z < 1 := by
  have := H_deriv_pos z
  simp only [H]; nlinarith

lemma rH_pos (z : ℝ) : 0 < r z * H z := mul_pos (r_pos z) (H_pos z)

lemma hasDerivAt_r' (z : ℝ) : HasDerivAt r (-(r z * H z)) z := by
  simpa [neg_mul] using hasDerivAt_r z

lemma hasDerivAt_H' (z : ℝ) : HasDerivAt H (1 - r z * H z) z := by
  refine (hasDerivAt_H z).congr_deriv ?_
  simp only [H]; ring

lemma hasDerivAt_log2Phi (z : ℝ) :
    HasDerivAt (fun x => Real.log (2 * normalCDF x)) (r z) z := by
  have h := ((hasDerivAt_normalCDF z).const_mul 2).log
    (mul_pos two_pos (normalCDF_pos z)).ne'
  refine h.congr_deriv ?_
  rw [r]; field_simp

lemma strictMono_H : StrictMono H :=
  strictMono_of_hasDerivAt_pos hasDerivAt_H' fun z => by linarith [rH_lt_one z]

lemma strictAnti_r : StrictAnti r :=
  strictAnti_of_hasDerivAt_neg hasDerivAt_r' fun z => by linarith [rH_pos z]

lemma continuous_r : Continuous r :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_r' z).continuousAt

lemma continuous_H' : Continuous H :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_H' z).continuousAt

/-- `1 + z h(z) = 1 + h² − r h > 0`. -/
lemma one_add_zH_pos (z : ℝ) : 0 < 1 + z * H z := by
  have h1 := rH_lt_one z
  have : z * H z = H z ^ 2 - r z * H z := by simp only [H]; ring
  nlinarith [sq_nonneg (H z)]

/-- The ratio `u(z) = z / λ(z)`. -/
noncomputable def u (z : ℝ) : ℝ := z / r z

lemma hasDerivAt_u (z : ℝ) : HasDerivAt u ((1 + z * H z) / r z) z := by
  have h := (hasDerivAt_id z).div (hasDerivAt_r' z) (r_pos z).ne'
  refine h.congr_deriv ?_
  have := r_pos z
  simp only [id]; field_simp; ring

lemma strictMono_u : StrictMono u :=
  strictMono_of_hasDerivAt_pos hasDerivAt_u fun z => div_pos (one_add_zH_pos z) (r_pos z)

lemma continuous_u : Continuous u :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_u z).continuousAt

lemma u_zero : u 0 = 0 := by simp [u]

lemma mono_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hs : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : MonotoneOn f (Set.Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Icc] at hx
    exact (hd x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx; exact hs x hx

lemma anti_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hs : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : AntitoneOn f (Set.Icc a b) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Icc] at hx
    exact (hd x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx; exact hs x hx

/-- `t(z) = 1 + m u(z) / π`. -/
noncomputable def tt (m z : ℝ) : ℝ := 1 + m * u z / Real.pi

/-- `L(z) = log(2Φ(z)) − z λ(z)/2`. -/
noncomputable def L (z : ℝ) : ℝ := Real.log (2 * normalCDF z) - z * r z / 2

/-- `D(z) = m L(z) − log t(z)`. -/
noncomputable def D (m z : ℝ) : ℝ := m * L z - Real.log (tt m z)

/-- `H_m(z) = π λ² + m z λ − 2`, equation (20). -/
noncomputable def Hm (m z : ℝ) : ℝ := Real.pi * r z ^ 2 + m * z * r z - 2

lemma hasDerivAt_L (z : ℝ) : HasDerivAt L (r z * (1 + z * H z) / 2) z := by
  have h := (hasDerivAt_log2Phi z).sub (((hasDerivAt_id z).mul (hasDerivAt_r' z)).div_const 2)
  refine h.congr_deriv ?_
  simp only [id]; ring

lemma hasDerivAt_tt (m z : ℝ) :
    HasDerivAt (tt m) (m * ((1 + z * H z) / r z) / Real.pi) z := by
  have h := (((hasDerivAt_u z).const_mul m).div_const Real.pi).const_add 1
  exact h

lemma tt_mono (m : ℝ) (hm : 0 < m) : StrictMono (tt m) := by
  intro a b hab
  have := strictMono_u hab
  unfold tt
  have hpi := Real.pi_pos
  have : m * u a / Real.pi < m * u b / Real.pi :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this hm) hpi
  linarith

lemma continuous_tt (m : ℝ) : Continuous (tt m) :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_tt m z).continuousAt

lemma hasDerivAt_D (m z : ℝ) (ht : 0 < tt m z) :
    HasDerivAt (D m) ((1 + z * H z) * m * Hm m z / (2 * Real.pi * r z * tt m z)) z := by
  have h := ((hasDerivAt_L z).const_mul m).sub ((hasDerivAt_tt m z).log ht.ne')
  refine h.congr_deriv ?_
  have hr := r_pos z
  have hpi := Real.pi_pos
  have htt : tt m z = 1 + m * (z / r z) / Real.pi := rfl
  rw [Hm]
  field_simp
  rw [htt]
  field_simp

lemma tt_zero (m : ℝ) : tt m 0 = 1 := by simp [tt, u_zero]

lemma L_zero : L 0 = 0 := by simp [L, normalCDF_zero]

lemma D_zero (m : ℝ) : D m 0 = 0 := by simp [D, L_zero, tt_zero]

lemma Hm_zero (m : ℝ) : Hm m 0 = 0 := by
  simp [Hm, pi_r_zero_sq]

lemma hasDerivAt_Hm (m z : ℝ) :
    HasDerivAt (Hm m)
      (r z * (m - m * H z ^ 2 - (2 * Real.pi - m) * (r z * H z))) z := by
  have h := ((((hasDerivAt_r' z).pow 2).const_mul Real.pi).add
    (((hasDerivAt_id z).const_mul m).mul (hasDerivAt_r' z))).sub_const 2
  refine h.congr_deriv ?_
  simp only [id, H]; ring

lemma r_zero_lt_one : r 0 < 1 := by
  have h := pi_r_zero_sq
  have hpi := Real.pi_gt_three
  have hr := r_pos 0
  nlinarith

/-- Equation (21): `H_m < 0` on `z < 0` for `m ≥ 6`. -/
lemma Hm_neg (m : ℝ) (hm : 6 ≤ m) (z : ℝ) (hz : z < 0) : Hm m z < 0 := by
  have hmono : StrictMonoOn (Hm m) (Set.Iic 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic 0)
    · exact fun x _ => (hasDerivAt_Hm m x).continuousAt.continuousWithinAt
    · intro x _; exact (hasDerivAt_Hm m x).hasDerivWithinAt
    · intro x hx
      rw [interior_Iic] at hx
      apply mul_pos (r_pos x)
      have hH : H x ≤ H 0 := strictMono_H.monotone (le_of_lt hx)
      have hHp := H_pos x
      have hsq : Real.pi * H x ^ 2 ≤ 2 := by
        rw [← pi_r_zero_sq, ← H_zero]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHp.le hH 2) Real.pi_pos.le
      have hρ := rH_lt_one x
      have hρ0 := rH_pos x
      have hpi1 := Real.pi_gt_d2
      have hpi2 := Real.pi_lt_d2
      rcases le_or_gt (2 * Real.pi) m with hc | hc
      · have : (2 * Real.pi - m) * (r x * H x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hρ0.le
        nlinarith
      · have : (2 * Real.pi - m) * (r x * H x) ≤ 2 * Real.pi - m := by
          have := mul_le_mul_of_nonneg_left hρ.le (by linarith : (0:ℝ) ≤ 2 * Real.pi - m)
          linarith
        nlinarith
  have := hmono (Set.mem_Iic.2 hz.le) (Set.mem_Iic.2 le_rfl) hz
  rwa [Hm_zero] at this

/-- `log y ≥ 2(y−1)/(y+1)` for `y ≥ 1` (first term of the series `log((1+x)/(1−x))`). -/
lemma log_ge_two_mul (y : ℝ) (hy : 1 ≤ y) : 2 * (y - 1) / (y + 1) ≤ Real.log y := by
  set x := (y - 1) / (y + 1) with hx
  have hy1 : 0 < y + 1 := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hy1.le
  have hx1 : x < 1 := by rw [hx, div_lt_one hy1]; linarith
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have hle := le_hasSum hs 0 (fun j _ => by positivity)
  have h1x : 0 < 1 - x := by linarith
  have hlog : Real.log (1 + x) - Real.log (1 - x) = Real.log y := by
    rw [← Real.log_div (by linarith) h1x.ne']
    congr 1
    rw [hx]; field_simp; ring
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_one, div_one, mul_one] at hle
  rw [hlog] at hle
  calc 2 * (y - 1) / (y + 1) = 2 * x := by rw [hx]; ring
    _ ≤ _ := hle

/-- `I(z) = log(μ/λ(z)) ≤ z h(z)` for `z ≥ 0` (mean value bound for `I' = h`). -/
lemma I_le (z : ℝ) (hz : 0 ≤ z) : Real.log (r 0) - Real.log (r z) ≤ z * H z := by
  have hd : ∀ w ∈ Set.Icc 0 z,
      HasDerivAt (fun w => w * H z + Real.log (r w)) (H z - H w) w := by
    intro w _
    have h := ((hasDerivAt_id w).mul_const (H z)).add ((hasDerivAt_r' w).log (r_pos w).ne')
    refine h.congr_deriv ?_
    have := r_pos w
    field_simp
    simp only [H]; ring
  have hmono := mono_Icc hd (fun w hw => by
    have := strictMono_H.monotone hw.2.le; linarith)
  have := hmono (Set.left_mem_Icc.2 hz) (Set.right_mem_Icc.2 hz) hz
  simp only [zero_mul, zero_add] at this
  linarith

/-- `M(z) = (2 − πλ²)/(zλ)`, equation (22). -/
noncomputable def Mf (z : ℝ) : ℝ := (2 - Real.pi * r z ^ 2) / (z * r z)

lemma N_nonneg (z : ℝ) (hz : 0 < z) :
    0 ≤ Real.pi * r z ^ 2 * (1 + z * H z) - 2 * (1 - z * H z) := by
  have hr0 := r_pos 0
  have hrz := r_pos z
  have hlt : r z < r 0 := strictAnti_r hz
  set ρ := r z / r 0 with hρ
  have hρ0 : 0 < ρ := div_pos hrz hr0
  have hρ1 : ρ < 1 := (div_lt_one hr0).2 hlt
  have hpir : Real.pi * r z ^ 2 = 2 * ρ ^ 2 := by
    rw [hρ, div_pow, ← pi_r_zero_sq]; field_simp
  have hI := I_le z hz.le
  have hlog : Real.log (1 / ρ ^ 2) = 2 * (Real.log (r 0) - Real.log (r z)) := by
    rw [hρ, div_pow, one_div_div, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]; push_cast; ring
  have hy : 1 ≤ 1 / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hge := log_ge_two_mul _ hy
  rw [hlog] at hge
  have hkey : 2 * (1 / ρ ^ 2 - 1) / (1 / ρ ^ 2 + 1) = 2 * ((1 - ρ ^ 2) / (1 + ρ ^ 2)) := by
    field_simp
  rw [hkey] at hge
  have hfrac : (1 - ρ ^ 2) / (1 + ρ ^ 2) ≤ z * H z := by linarith
  rw [div_le_iff₀ (by positivity)] at hfrac
  rw [hpir]; nlinarith

lemma hasDerivAt_Mf (z : ℝ) (hz : z ≠ 0) :
    HasDerivAt Mf ((Real.pi * r z ^ 2 * (1 + z * H z) - 2 * (1 - z * H z)) / (z ^ 2 * r z)) z := by
  have hr := r_pos z
  have h := ((((hasDerivAt_r' z).pow 2).const_mul Real.pi).const_sub 2).div
    ((hasDerivAt_id z).mul (hasDerivAt_r' z)) (mul_ne_zero hz hr.ne')
  refine h.congr_deriv ?_
  simp only [id, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

lemma Mf_mono : MonotoneOn Mf (Set.Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
  · exact fun x hx => (hasDerivAt_Mf x (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ioi] at hx
    exact (hasDerivAt_Mf x (ne_of_gt hx)).hasDerivWithinAt
  · intro x hx; rw [interior_Ioi] at hx
    exact div_nonneg (N_nonneg x hx) (by have := r_pos x; positivity)

lemma Hm_eq_Mf (m z : ℝ) (hz : 0 < z) : Hm m z = z * r z * (m - Mf z) := by
  have := r_pos z
  rw [Hm, Mf]; field_simp; ring

/-- The bracket of (14) at test point `z`: `log(2Φ) + λ²/2 − h²/(2A)`, `A = 1 + (π/m)(t−1)`. -/
noncomputable def brk (m t z : ℝ) : ℝ :=
  Real.log (2 * normalCDF z) + r z ^ 2 / 2 - H z ^ 2 / (2 * (1 + Real.pi / m * (t - 1)))

lemma A_tt (m z : ℝ) (hm : 0 < m) : 1 + Real.pi / m * (tt m z - 1) = H z / r z := by
  have := r_pos z
  have hpi := Real.pi_pos
  simp only [tt, u, H]; field_simp; ring

/-- At `t = t(z)` the bracket equals `L(z)` (the stationary relation `h = Aλ`). -/
lemma brk_tt (m z : ℝ) (hm : 0 < m) : brk m (tt m z) z = L z := by
  rw [brk, A_tt m z hm, L]
  have hr := r_pos z
  have hH := H_pos z
  field_simp
  simp only [H]; ring

lemma hasDerivAt_brk (A w : ℝ) :
    HasDerivAt (fun w => Real.log (2 * normalCDF w) + r w ^ 2 / 2 - H w ^ 2 / (2 * A))
      ((1 - r w * H w) * (r w - H w / A)) w := by
  have h := ((hasDerivAt_log2Phi w).add (((hasDerivAt_r' w).pow 2).div_const 2)).sub
    (((hasDerivAt_H' w).pow 2).div_const (2 * A))
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

/-- For fixed `t`, the stationary point of the bracket is its global maximum. -/
lemma brk_le_stationary (m zs w : ℝ) (hm : 0 < m) :
    brk m (tt m zs) w ≤ brk m (tt m zs) zs := by
  set A := 1 + Real.pi / m * (tt m zs - 1) with hA
  have hAeq : A = 1 + u zs := by
    rw [hA, A_tt m zs hm]; simp only [u, H]; field_simp [(r_pos zs).ne']; ring
  have hApos : 0 < A := by rw [hA, A_tt m zs hm]; exact div_pos (H_pos zs) (r_pos zs)
  have hsign : ∀ x, (1 - r x * H x) * (r x - H x / A) =
      (1 - r x * H x) * r x * (A - 1 - u x) / A := by
    intro x; have := r_pos x; simp only [u, H]; field_simp; ring
  have hd : ∀ x ∈ Set.univ, HasDerivAt (fun w => Real.log (2 * normalCDF w) + r w ^ 2 / 2 -
      H w ^ 2 / (2 * A)) ((1 - r x * H x) * (r x - H x / A)) x := fun x _ => hasDerivAt_brk A x
  show (fun w => Real.log (2 * normalCDF w) + r w ^ 2 / 2 - H w ^ 2 / (2 * A)) w ≤
    (fun w => Real.log (2 * normalCDF w) + r w ^ 2 / 2 - H w ^ 2 / (2 * A)) zs
  rcases le_total w zs with h | h
  · refine mono_Icc (fun x _ => hasDerivAt_brk A x) (fun x hx => ?_)
      (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
    rw [hsign]
    have := strictMono_u.monotone hx.2.le
    have := rH_lt_one x
    have := r_pos x
    apply div_nonneg _ hApos.le
    apply mul_nonneg (mul_nonneg (by linarith) (r_pos x).le); linarith
  · refine anti_Icc (fun x _ => hasDerivAt_brk A x) (fun x hx => ?_)
      (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
    rw [hsign]
    have := strictMono_u.monotone hx.1.le
    have := rH_lt_one x
    apply div_nonpos_of_nonpos_of_nonneg _ hApos.le
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (r_pos x).le); linarith

lemma normalPDF_neg' (x : ℝ) : normalPDF (-x) = normalPDF x := by
  rw [normalPDF_eq, normalPDF_eq]; ring_nf

lemma r_neg_two_le : r (-2) ≤ 5 / 2 := by
  have h := mills_lower 2 (by norm_num)
  have hp := normalPDF_pos 2
  have hc := normalCDF_pos (-2)
  rw [r, normalPDF_neg', div_le_iff₀ hc]
  norm_num at h; linarith

lemma tt_neg_two (m : ℝ) (hm : 6 ≤ m) : tt m (-2) < 0 := by
  have hr := r_pos (-2)
  have hle := r_neg_two_le
  have hu : u (-2) ≤ -4 / 5 := by
    rw [u, div_le_iff₀ hr]; nlinarith
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  rw [tt, add_div', div_neg_iff] <;> [skip; exact hpi0.ne']
  right; constructor
  · nlinarith
  · exact hpi0

lemma tt_four (m : ℝ) (hm : 6 ≤ m) : m < tt m 4 := by
  have hr := r_pos 4
  have hlt : r 4 < 1 := (strictAnti_r (by norm_num : (0:ℝ) < 4)).trans r_zero_lt_one
  have hu : 4 < u 4 := by rw [u, lt_div_iff₀ hr]; linarith
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have : m ≤ m * u 4 / Real.pi := by rw [le_div_iff₀ hpi0]; nlinarith
  unfold tt; linarith

lemma exists_tt_eq (m : ℝ) (hm : 6 ≤ m) (t : ℝ) (ht0 : 0 < t) (htm : t ≤ m) :
    ∃ z, tt m z = t := by
  have h := intermediate_value_Icc (show (-2:ℝ) ≤ 4 by norm_num) (continuous_tt m).continuousOn
  obtain ⟨z, _, hz⟩ := h ⟨(tt_neg_two m hm).le.trans ht0.le, htm.trans (tt_four m hm).le⟩
  exact ⟨z, hz⟩

lemma c_bounds : (0.3984 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ ∧
    (Real.sqrt (2 * Real.pi))⁻¹ < 0.3991 := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hs := sqrt_two_pi_pos
  have hs1 : Real.sqrt (2 * Real.pi) < 2.51 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hs2 : (2.5059 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hs]; refine hs1.trans ?_; norm_num
  · rw [inv_lt_comm₀ hs (by norm_num)]; refine lt_trans ?_ hs2; norm_num

lemma E_bounds : (0.88247 : ℝ) < Real.exp (-1/8) ∧ Real.exp (-1/8) < 0.8825 := by
  have h := Real.exp_bound (x := -1/8) (by norm_num [abs_of_neg]) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num [abs_of_neg] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma normalPDF_half : normalPDF (1/2) = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1/8) := by
  rw [normalPDF_eq]; norm_num

lemma Phi_half_bounds :
    1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * (23 / 48) ≤ normalCDF (1/2) ∧
    normalCDF (1/2) ≤ 1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * (1 / 2) := by
  set c := (Real.sqrt (2 * Real.pi))⁻¹ with hc
  have hcpos : 0 < c := inv_pos.2 sqrt_two_pi_pos
  constructor
  · have hd : ∀ x ∈ Set.Icc (0:ℝ) (1/2), HasDerivAt (fun x => normalCDF x - c * (x - x ^ 3 / 6))
        (normalPDF x - c * (1 - x ^ 2 / 2)) x := by
      intro x _
      have h := (hasDerivAt_normalCDF x).sub
        (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).const_mul c)
      refine h.congr_deriv ?_
      ring
    have hm := mono_Icc hd (fun x _ => by
      rw [normalPDF_eq, ← hc, sub_nonneg]
      apply mul_le_mul_of_nonneg_left _ hcpos.le
      have := Real.add_one_le_exp (-(x ^ 2) / 2)
      linarith)
    have := hm (Set.left_mem_Icc.2 (by norm_num)) (Set.right_mem_Icc.2 (by norm_num))
      (by norm_num)
    simp only [normalCDF_zero] at this
    norm_num at this ⊢; linarith
  · have hd : ∀ x ∈ Set.Icc (0:ℝ) (1/2), HasDerivAt (fun x => normalCDF x - c * x)
        (normalPDF x - c) x := by
      intro x _
      have h := (hasDerivAt_normalCDF x).sub ((hasDerivAt_id x).const_mul c)
      refine h.congr_deriv ?_
      ring
    have hm := anti_Icc hd (fun x _ => by
      rw [normalPDF_eq, ← hc, sub_nonpos]
      have : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
      nlinarith)
    have := hm (Set.left_mem_Icc.2 (by norm_num)) (Set.right_mem_Icc.2 (by norm_num))
      (by norm_num)
    simp only [normalCDF_zero] at this
    norm_num at this ⊢; linarith

/-- The endpoint certificate (23)–(27): at the test point `z₀ = 1/2` and `t = m`, the bound
`m · bracket − log m > 0` holds for every `m ≥ 6`. -/
lemma endpoint (m : ℝ) (hm : 6 ≤ m) : Real.log m < m * brk m m (1/2) := by
  obtain ⟨hc1, hc2⟩ := c_bounds
  obtain ⟨hE1, hE2⟩ := E_bounds
  obtain ⟨hP1, hP2⟩ := Phi_half_bounds
  set c := (Real.sqrt (2 * Real.pi))⁻¹ with hc
  set E := Real.exp (-1/8) with hE
  set P := normalCDF (1/2) with hP
  have hφ : normalPDF (1/2) = c * E := normalPDF_half
  have hPl : (0.6909 : ℝ) ≤ P := by nlinarith
  have hPu : P ≤ 0.6996 := by nlinarith
  have hφl : (0.3515 : ℝ) ≤ c * E := by nlinarith
  have hφu : c * E ≤ 0.3523 := by nlinarith
  have ha : r (1/2) = c * E / P := by rw [r, hφ]
  have hPpos : 0 < P := by linarith
  have hal : (0.5024 : ℝ) ≤ r (1/2) := by
    rw [ha, le_div_iff₀ hPpos]; nlinarith
  have hau : r (1/2) ≤ 0.51 := by
    rw [ha, div_le_iff₀ hPpos]; nlinarith
  have hpi1 := Real.pi_gt_d2
  have hmpos : (0:ℝ) < m := by linarith
  have hA : 1 + Real.pi * 5 / 6 ≤ 1 + Real.pi / m * (m - 1) := by
    have : Real.pi / m * (m - 1) = Real.pi * (1 - 1 / m) := by field_simp
    rw [this]
    have : 1 / m ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hm
    nlinarith
  have hA0 : (3.6 : ℝ) < 1 + Real.pi * 5 / 6 := by nlinarith
  have hb : H (1/2) ≤ 1.01 := by simp only [H]; linarith
  have hb0 : 0 < H (1/2) := H_pos _
  have hquad : H (1/2) ^ 2 / (2 * (1 + Real.pi / m * (m - 1))) ≤ 0.1411 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlog : (0.3205 : ℝ) ≤ Real.log (2 * P) := by
    have h1 := log_ge_two_mul (2 * P) (by linarith)
    have h2 : (0.3205 : ℝ) ≤ 2 * (2 * P - 1) / (2 * P + 1) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hbrk : (0.305 : ℝ) ≤ brk m m (1/2) := by
    rw [brk]; nlinarith
  -- `log m ≤ 1 + m/e²`
  have he : (7.389 : ℝ) < Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hlogm : Real.log m ≤ 1 + m / Real.exp 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < m / Real.exp 2 by positivity)
    rw [Real.log_div hmpos.ne' (Real.exp_pos 2).ne', Real.log_exp] at this
    linarith
  have hme : m / Real.exp 2 ≤ m / 7.389 := div_le_div_of_nonneg_left hmpos.le (by norm_num) he.le
  have hprod : 0.305 * m ≤ m * brk m m (1/2) := by nlinarith
  have : m / 7.389 = m * (1 / 7.389) := by ring
  linarith

lemma D_deriv_factor_pos (m x : ℝ) (hm : 0 < m) (ht : 0 < tt m x) :
    0 < (1 + x * H x) * m / (2 * Real.pi * r x * tt m x) := by
  have := one_add_zH_pos x
  have := r_pos x
  have := Real.pi_pos
  positivity

lemma hasDerivAt_D' (m x : ℝ) (hm : 0 < m) (ht : 0 < tt m x) :
    HasDerivAt (D m) ((1 + x * H x) * m / (2 * Real.pi * r x * tt m x) * Hm m x) x := by
  refine (hasDerivAt_D m x ht).congr_deriv ?_
  ring

/-- Equation (19) in the `z`-parametrization: `D_m ≥ 0` wherever `0 < t(z) ≤ m`. -/
lemma D_nonneg (m : ℝ) (hm : 6 ≤ m) (z : ℝ) (ht0 : 0 < tt m z) (htm : tt m z ≤ m) :
    0 ≤ D m z := by
  have hmpos : 0 < m := by linarith
  have hmono := tt_mono m hmpos
  rcases le_or_gt z 0 with hz | hz
  · -- the interval below one: `D` decreases to `D(0) = 0`
    have htpos : ∀ x ∈ Set.Icc z 0, 0 < tt m x := fun x hx =>
      ht0.trans_le (hmono.monotone hx.1)
    have hanti := anti_Icc (f := D m) (fun x hx => hasDerivAt_D' m x hmpos (htpos x hx))
      (fun x hx => mul_nonpos_of_nonneg_of_nonpos
        (D_deriv_factor_pos m x hmpos (htpos x (Set.Ioo_subset_Icc_self hx))).le
        (Hm_neg m hm x hx.2).le)
    have := hanti (Set.left_mem_Icc.2 hz) (Set.right_mem_Icc.2 hz) hz
    rwa [D_zero] at this
  · -- the interval above one reduces to its endpoints
    obtain ⟨zm, hzm⟩ := exists_tt_eq m hm m (by linarith) le_rfl
    have hzzm : z ≤ zm := hmono.le_iff_le.mp (htm.trans_eq hzm.symm)
    have htpos : ∀ x, 0 < x → 0 < tt m x := fun x hx => by
      have := hmono hx; rw [tt_zero] at this; linarith
    by_cases hcase : ∃ w ∈ Set.Ioc 0 z, m < Mf w
    · obtain ⟨w, hw, hMw⟩ := hcase
      have hanti := anti_Icc (f := D m) (a := w) (b := zm)
        (fun x hx => hasDerivAt_D' m x hmpos (htpos x (hw.1.trans_le hx.1)))
        (fun x hx => by
          have hx0 : 0 < x := hw.1.trans hx.1
          apply mul_nonpos_of_nonneg_of_nonpos (D_deriv_factor_pos m x hmpos (htpos x hx0)).le
          rw [Hm_eq_Mf m x hx0]
          have hM : Mf w ≤ Mf x := Mf_mono hw.1 hx0 hx.1.le
          have := r_pos x
          apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith)
      have hle := hanti ⟨hw.2, hzzm⟩ ⟨hw.2.trans hzzm, le_rfl⟩ hzzm
      have hDzm : D m zm = m * brk m (tt m zm) zm - Real.log m := by
        rw [D, brk_tt m zm hmpos, hzm]
      have hmax := brk_le_stationary m zm (1/2) hmpos
      rw [hzm] at hmax
      have hend := endpoint m hm
      rw [hzm] at hDzm
      have : m * brk m m (1/2) ≤ m * brk m m zm := mul_le_mul_of_nonneg_left hmax hmpos.le
      linarith
    · push Not at hcase
      have hmon := mono_Icc (f := D m) (a := 0) (b := z)
        (fun x hx => hasDerivAt_D' m x hmpos (by
          rcases hx.1.eq_or_lt with h | h
          · rw [← h, tt_zero]; norm_num
          · exact htpos x h))
        (fun x hx => by
          apply mul_nonneg (D_deriv_factor_pos m x hmpos (htpos x hx.1)).le
          rw [Hm_eq_Mf m x hx.1]
          have := hcase x ⟨hx.1, hx.2.le⟩
          have := r_pos x
          apply mul_nonneg (by have := hx.1; positivity); linarith)
      have := hmon (Set.left_mem_Icc.2 hz.le) (Set.right_mem_Icc.2 hz.le) hz.le
      rwa [D_zero] at this

end Eq19

open Eq19 in
theorem solution (m : ℕ) (hm : 6 ≤ m) (t : ℝ) (ht0 : 0 < t) (htm : t ≤ m) :
    ∃ z : ℝ, Real.log t ≤
      (m : ℝ) * (Real.log (2 * cdf (gaussianReal 0 1) z) +
        (STOC2027BoolCSP.Approximation.phi z / cdf (gaussianReal 0 1) z) ^ 2 / 2 -
        (z + STOC2027BoolCSP.Approximation.phi z / cdf (gaussianReal 0 1) z) ^ 2 /
          (2 * (1 + Real.pi / m * (t - 1)))) := by
  have hm' : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  obtain ⟨z, hz⟩ := exists_tt_eq m hm' t ht0 htm
  refine ⟨z, ?_⟩
  have hexpr : Real.log (2 * cdf (gaussianReal 0 1) z) +
        (STOC2027BoolCSP.Approximation.phi z / cdf (gaussianReal 0 1) z) ^ 2 / 2 -
        (z + STOC2027BoolCSP.Approximation.phi z / cdf (gaussianReal 0 1) z) ^ 2 /
          (2 * (1 + Real.pi / m * (t - 1))) = brk m t z := by
    simp only [brk, cdf_eq_normalCDF, phi_eq, H, r]
  rw [hexpr, ← hz, brk_tt m z hmpos]
  have := D_nonneg m hm' z (by rw [hz]; exact ht0) (by rw [hz]; exact htm)
  rw [D, hz] at this
  rw [hz]
  linarith
