-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P19.powerQuotient_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:13:13.49298+00:00
-- url     : https://prove2.me/submissions/cdb97588-f609-4eed-9d1d-2126f98dfe67

import Definitions.hex_79.hex_1e.Def_QAlgorithms_Papers_Independent_Intakethird100_P19
set_option maxHeartbeats 1200000
noncomputable section

open QAlgorithms QAlgorithms.Entanglement Filter

open scoped Matrix ComplexOrder ComplexConjugate ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Intakethird100.P19

open QAlgorithms.Papers.Independent.Information100.P21 (Op FiniteLOCC)

open QAlgorithms.Papers.Independent.Information100.P19 (Bip)

open QAlgorithms.Papers.Independent.Information100.P69 (CP)

open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

open QAlgorithms.Papers.Independent.Dependency50.P19 (epr)

/-- Lemma 23, PDF p.29: scalar quotient bound; every denominator is guarded. -/
theorem solution (x y r : ℝ) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (hr : (-1 < r ∧ r < 0) ∨ (0 < r ∧ r < 1)) :
    (1 / r) * ((Real.rpow x r - Real.rpow y r) / (x - y)) ≤
      Real.rpow (Real.sqrt (x * y)) (r - 1) := by
  have hr0 : r ≠ 0 := by rcases hr with h | h <;> linarith [h.1,h.2]
  have har : |r| ≤ 1 := abs_le.mpr (by rcases hr with h | h <;> constructor <;> linarith [h.1,h.2])
  let f := fun z : ℝ => Real.sinh z - Real.sinh (r*z)/r
  have df (z : ℝ) : HasDerivAt f (Real.cosh z-Real.cosh (r*z)) z := by
    have h := (Real.hasDerivAt_sinh z).sub (((Real.hasDerivAt_sinh (r*z)).comp z ((hasDerivAt_id z).const_mul r)).div_const r)
    have h' : HasDerivAt f (Real.cosh z - (Real.cosh (r*z)*(r*1))/r) z := h
    rwa [show Real.cosh (r*z)*(r*1)/r = Real.cosh (r*z) by field_simp [hr0]] at h'
  have mono : Monotone f := monotone_of_deriv_nonneg (fun z => (df z).differentiableAt) (fun z => by
    rw [(df z).deriv]; apply sub_nonneg.mpr; apply Real.cosh_le_cosh.mpr
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right har (abs_nonneg z))
  have main (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : y < x) :
      (1/r)*((Real.rpow x r-Real.rpow y r)/(x-y)) ≤ Real.rpow (Real.sqrt (x*y)) (r-1) := by
    let m := (Real.log x + Real.log y)/2
    let u := (Real.log x - Real.log y)/2
    have hu : 0 ≤ u := by dsimp [u]; linarith [Real.strictMonoOn_log hy hx hxy]
    have hs : Real.sinh (r*u)/r ≤ Real.sinh u := by
      simpa [f, sub_nonneg] using (mono hu)
    have expand (z : ℝ) : Real.exp (Real.log x*z)-Real.exp (Real.log y*z) = 2*Real.exp (m*z)*Real.sinh (z*u) := by
      have h1 : Real.log x*z=m*z+z*u := by dsimp [m,u]; ring
      have h2 : Real.log y*z=m*z+ -(z*u) := by dsimp [m,u]; ring
      rw [h1,h2,Real.exp_add,Real.exp_add,Real.sinh_eq]; ring
    have hdiff : x-y=2*Real.exp m*Real.sinh u := by simpa [Real.exp_log hx,Real.exp_log hy] using expand 1
    have hroot : Real.sqrt (x*y) = Real.exp m := by
      have hprod : x*y = (Real.exp m)^2 := by
        rw [pow_two, ← Real.exp_add, show m+m=Real.log x+Real.log y by dsimp [m]; ring, Real.exp_add, Real.exp_log hx, Real.exp_log hy]
      rw [hprod,Real.sqrt_sq (Real.exp_pos _).le]
    have hscale : Real.exp (m*(r-1))*Real.exp m=Real.exp (m*r) := by rw [←Real.exp_add]; congr 1; ring
    have bound := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*Real.exp (m*r) by positivity)
    rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hxy)]
    change (1/r)*(x^r-y^r) ≤ (Real.sqrt (x*y))^(r-1)*(x-y)
    rw [Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hy,expand,hroot,Real.rpow_def_of_pos (Real.exp_pos m),Real.log_exp,hdiff]
    calc
      (1/r)*(2*Real.exp (m*r)*Real.sinh (r*u)) = 2*Real.exp (m*r)*(Real.sinh (r*u)/r) := by ring
      _ ≤ 2*Real.exp (m*r)*Real.sinh u := bound
      _ = _ := by rw [←hscale]; ring
  rcases lt_or_gt_of_ne hne with h | h
  · have eq : (Real.rpow x r-Real.rpow y r)/(x-y) = (Real.rpow y r-Real.rpow x r)/(y-x) := by
      rw [show Real.rpow x r-Real.rpow y r = -(Real.rpow y r-Real.rpow x r) by ring, show x-y= -(y-x) by ring, neg_div_neg_eq]
    rw [eq,mul_comm x y]
    exact main y x hy hx h
  · exact main x y hx hy h
