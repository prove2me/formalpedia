-- Prove2me | solution 1 for MeasSmoothPA.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:01:27.51149+00:00
-- url     : https://prove2.me/submissions/4379d543-f961-4204-b117-7eef38645c44

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures

open Matrix
open scoped Kronecker ComplexOrder ENNReal

open MeasSmoothPA

/-- The real Cauchy–Schwarz step: a nonnegative quadratic `p - 2 t r + t² q` forces
`r ≤ √q √p`. -/
private theorem quad_le_sqrt (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ t : ℝ, 0 ≤ p - 2 * t * r + t ^ 2 * q) : r ≤ Real.sqrt q * Real.sqrt p := by
  rcases le_or_gt r 0 with hr | hr
  · exact hr.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rcases eq_or_lt_of_le hq with hq0 | hqpos
  · exfalso
    have := h ((p + 1) / (2 * r))
    rw [← hq0] at this
    have e : 2 * ((p + 1) / (2 * r)) * r = p + 1 := by field_simp
    nlinarith
  · have h1 := h (r / q)
    have e : p - 2 * (r / q) * r + (r / q) ^ 2 * q = p - r ^ 2 / q := by
      field_simp; ring
    rw [e] at h1
    have h2 : r ^ 2 ≤ q * p := by
      have := (div_le_iff₀ hqpos).mp (by linarith : r ^ 2 / q ≤ p)
      linarith
    rw [← Real.sqrt_mul hq]
    exact Real.le_sqrt_of_sq_le h2

theorem solution {d : Type*} [Fintype d] [DecidableEq d] (σ H : Matrix d d ℂ)
    (hσ : σ.PosSemidef) (hH : H.IsHermitian) (hfin : buresNorm σ H ≠ ⊤) :
    ENNReal.ofReal (traceNorm H) ≤
      buresNorm σ H * ENNReal.ofReal (Real.sqrt σ.trace.re) := by
  classical
  -- a Hermitian preimage `Z` of `H` under `𝒥_σ`
  have hex : ∃ Z : Matrix d d ℂ, Z.IsHermitian ∧ Jop σ Z = H := by
    by_contra hne
    apply hfin
    unfold buresNorm buresSq
    rw [dif_neg hne]
    simp
  obtain ⟨hZH, hJ⟩ := hex.choose_spec
  set Z := hex.choose with hZdef
  have hσH : σᴴ = σ := hσ.isHermitian.eq
  have hZH' : Zᴴ = Z := hZH.eq
  -- `‖H‖_σ² = Tr H Z = Tr Z σ Z`
  have hHZ : (H * Z).trace.re = (Z * σ * Z).trace.re := by
    rw [← hJ]
    unfold Jop
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add]
    have e1 : (σ * Z * Z).trace = (Z * σ * Z).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [e1, Matrix.mul_assoc Z σ Z]
    simp only [smul_eq_mul, Complex.mul_re]
    norm_num
    ring
  have hq : 0 ≤ (Z * σ * Z).trace.re := by
    have := hσ.conjTranspose_mul_mul_same Z
    rw [hZH'] at this
    exact (Complex.nonneg_iff.mp this.trace_nonneg).1
  have hp : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
  have hbn : buresNorm σ H = ENNReal.ofReal (Real.sqrt (H * Z).trace.re) := by
    unfold buresNorm buresSq
    rw [dif_pos hex, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (by rw [hHZ]; exact hq) (by norm_num)]
  -- the sign unitary `U = sgn(H)` with `U² = 1` and `U H = |H|`
  have hfinH : (spectrum ℝ H).Finite := Matrix.finite_real_spectrum
  have hsa : IsSelfAdjoint H := hH
  set s : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1 with hs
  set U := cfc s H with hU
  have hUH : Uᴴ = U := (cfc_predicate s H : IsSelfAdjoint (cfc s H))
  have hUU : U * U = 1 := by
    rw [hU, ← cfc_mul s s H (hfinH.continuousOn _) (hfinH.continuousOn _)]
    rw [show (fun x => s x * s x) = (fun _ => (1 : ℝ)) by
      funext x; simp only [hs]; split_ifs <;> norm_num]
    exact cfc_const_one ℝ H
  have htn : traceNorm H = (U * H).trace.re := by
    unfold traceNorm
    rw [hH.eq]
    have h1 : H * H = cfc (fun x : ℝ => x * x) H := by
      rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) H, cfc_id' ℝ H]
    have h2 : U * H = cfc (fun x => s x * x) H := by
      rw [hU, cfc_mul s (fun x : ℝ => x) H (hfinH.continuousOn _), cfc_id' ℝ H]
    rw [h1, h2, ← cfc_comp Real.sqrt (fun x : ℝ => x * x) H]
    congr 2
    apply cfc_congr
    intro x _
    simp only [Function.comp, hs]
    split_ifs with hx
    · rw [Real.sqrt_mul_self hx, one_mul]
    · push Not at hx
      rw [show x * x = (-x) * (-x) by ring, Real.sqrt_mul_self (by linarith)]
      ring
  -- `Tr U H = Re Tr U σ Z`
  have hr : (U * H).trace.re = (U * σ * Z).trace.re := by
    rw [← hJ]
    unfold Jop
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add]
    have e1 : (U * (Z * σ)).trace.re = (U * σ * Z).trace.re := by
      have : (U * (Z * σ)).trace = (Z * σ * U).trace := Matrix.trace_mul_comm _ _
      rw [this]
      have h2 : (Z * σ * U) = (U * σ * Z)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZH', hσH, hUH, Matrix.mul_assoc]
      rw [h2, Matrix.trace_conjTranspose]
      simp
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re]
    rw [e1, ← Matrix.mul_assoc]
    norm_num
    ring
  -- positivity of `Tr (U - tZ) σ (U - tZ)`
  have hquad : ∀ t : ℝ,
      0 ≤ σ.trace.re - 2 * t * (U * σ * Z).trace.re + t ^ 2 * (Z * σ * Z).trace.re := by
    intro t
    have hpsd := hσ.conjTranspose_mul_mul_same (U - (t : ℂ) • Z)
    have h0 := (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
    have hadj : (U - (t : ℂ) • Z)ᴴ = U - (t : ℂ) • Z := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hUH, hZH']
      simp
    rw [hadj] at h0
    have hUσU : (U * σ * U).trace = σ.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have hZσU : (Z * σ * U).trace.re = (U * σ * Z).trace.re := by
      have h2 : (Z * σ * U) = (U * σ * Z)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZH', hσH, hUH, Matrix.mul_assoc]
      rw [h2, Matrix.trace_conjTranspose]
      simp
    have hexp : ((U - (t : ℂ) • Z) * σ * (U - (t : ℂ) • Z)).trace.re =
        σ.trace.re - 2 * t * (U * σ * Z).trace.re + t ^ 2 * (Z * σ * Z).trace.re := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, Complex.sub_re, smul_eq_mul, smul_smul]
      rw [hUσU]
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      rw [hZσU]
      ring
    rw [hexp] at h0
    exact h0
  -- conclusion
  rw [hbn, htn, hr, hHZ, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact quad_le_sqrt _ _ _ hp hq hquad
