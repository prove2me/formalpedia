-- Prove2me | solution 1 for SymBoolFunc.interpolant_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:00:42.957566+00:00
-- url     : https://prove2.me/submissions/54760509-a3ab-42b2-9af9-ab3d011f2886

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Theorems.hex_51.hex_23.Thm_SymBoolFunc_exterior_hermite
import Theorems.hex_7f.hex_e3.Thm_SymBoolFunc_tanh_lipschitz_near_zero
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

namespace SymBoolFunc

open Polynomial Finset

theorem xCoord_add_ne_zero {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    xCoord n z + n ≠ 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold xCoord
  rw [div_add' _ _ _ h2]
  refine div_ne_zero ?_ h2
  intro h
  apply hn'
  linear_combination h / 2

theorem lamCoord_xCoord {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    lamCoord n (xCoord n z) = z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h3 := xCoord_add_ne_zero hn hz
  unfold lamCoord
  rw [div_eq_iff h3]
  unfold xCoord
  field_simp
  ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Complex
open scoped Real

/-- The weight `s(ζ) = (2 (cosh ρ + cos θ))^{1/2}` of Lemma `lem:coordinates-near-minus-one`(c). -/
noncomputable def weightS (ζ : ℂ) : ℝ := Real.sqrt (2 * (Real.cosh ζ.re + Real.cos ζ.im))

theorem neg_exp_rootZeta {lam : ℂ} (h : lam ≠ 0) : -Complex.exp (rootZeta lam) = lam := by
  rw [rootZeta, Complex.exp_log (neg_ne_zero.mpr h), neg_neg]

theorem tanh_half_eq {ζ : ℂ} (h : Complex.exp ζ + 1 ≠ 0) :
    Complex.tanh (ζ / 2) = (Complex.exp ζ - 1) / (Complex.exp ζ + 1) := by
  have he : Complex.exp ζ = Complex.exp (ζ / 2) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hc : Complex.cosh (ζ / 2) ≠ 0 := by
    rw [Complex.cosh]
    intro hc
    apply h
    have h2 : Complex.exp (ζ / 2) + Complex.exp (-(ζ / 2)) = 0 := by
      linear_combination 2 * hc
    rw [he]
    have : Complex.exp (-(ζ / 2)) * Complex.exp (ζ / 2) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination Complex.exp (ζ / 2) * h2 - this
  rw [Complex.tanh_eq_sinh_div_cosh, div_eq_div_iff hc h, Complex.sinh, Complex.cosh, he]
  have : Complex.exp (-(ζ / 2)) * Complex.exp (ζ / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (-Complex.exp (ζ / 2)) * this

theorem normSq_exp_add_one (ζ : ℂ) :
    Complex.normSq (Complex.exp ζ + 1) =
      Real.exp ζ.re * (2 * (Real.cosh ζ.re + Real.cos ζ.im)) := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.exp_re, Complex.exp_im, Complex.one_re,
    Complex.one_im, add_zero, Real.cosh_eq]
  have h := Real.sin_sq_add_cos_sq ζ.im
  have he : Real.exp ζ.re * Real.exp (-ζ.re) = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp ζ.re ^ 2 * h - he

theorem weightS_sq (ζ : ℂ) : weightS ζ ^ 2 = 2 * (Real.cosh ζ.re + Real.cos ζ.im) := by
  rw [weightS, Real.sq_sqrt]
  nlinarith [Real.one_le_cosh ζ.re, Real.neg_one_le_cos ζ.im]

/-- Lemma `lem:angles-and-weights`(c). -/
theorem weightS_pow_inv_le_of_near (n : ℕ) {ρ θ θ' : ℝ} (hθ : |θ| ≤ θ') (hθ' : θ' < π) :
    (weightS ⟨ρ, θ⟩ ^ n)⁻¹ ≤ ((2 * Real.cos (θ' / 2)) ^ n)⁻¹ := by
  have hθ0 : 0 ≤ θ' := (abs_nonneg θ).trans hθ
  have hc2pos : 0 < Real.cos (θ' / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos : Real.cos θ' ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hθ'.le hθ
  have hc : Real.cos θ' = 2 * Real.cos (θ' / 2) ^ 2 - 1 := by
    rw [Real.cos_sq (θ' / 2)]; ring_nf
  have hsq : (2 * Real.cos (θ' / 2)) ^ 2 ≤ weightS ⟨ρ, θ⟩ ^ 2 := by
    rw [weightS_sq]
    simp only
    nlinarith [Real.one_le_cosh ρ]
  have hle : 2 * Real.cos (θ' / 2) ≤ weightS ⟨ρ, θ⟩ :=
    (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) two_ne_zero).mp hsq
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle n)

/-- Equation `eq:coordinate-tanh`: `x_λ = -n tanh(ζ/2)` for `λ = -e^ζ ≠ 1`. -/
theorem xCoord_neg_exp (n : ℕ) {ζ : ℂ} (h : -Complex.exp ζ ≠ 1) :
    xCoord n (-Complex.exp ζ) = -(n : ℂ) * Complex.tanh (ζ / 2) := by
  have h1 : Complex.exp ζ + 1 ≠ 0 := by
    intro h'; apply h; linear_combination -h'
  have h2 : (1 : ℂ) - -Complex.exp ζ ≠ 0 := by rw [sub_neg_eq_add, add_comm]; exact h1
  rw [tanh_half_eq h1, xCoord]
  field_simp
  ring

/-- Lemma `lem:coordinates-near-minus-one`(c): `|1-λ|^2 = e^ρ s(ζ)^2`. -/
theorem norm_one_add_exp_sq (ζ : ℂ) :
    ‖1 - -Complex.exp ζ‖ ^ 2 = Real.exp ζ.re * weightS ζ ^ 2 := by
  rw [sub_neg_eq_add, add_comm, Complex.sq_norm, normSq_exp_add_one, weightS_sq]

theorem norm_one_add_exp (ζ : ℂ) :
    ‖1 - -Complex.exp ζ‖ = Real.exp (ζ.re / 2) * weightS ζ := by
  have h := norm_one_add_exp_sq ζ
  have hs : 0 ≤ weightS ζ := Real.sqrt_nonneg _
  have he : Real.exp ζ.re = Real.exp (ζ.re / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [he, ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {R : Type*} [CommRing R]

theorem map_twoSidedRecurrence_value {S : Type*} [CommRing S] (f : R →+* S)
    (y : ℤ → R) (P : R[X]) (k : ℤ) :
    f (P.sum (fun j a ↦ y (k + j) * a)) =
      (P.map f).sum (fun j a ↦ f (y (k + j)) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Polynomial.sum_fin (fun j a ↦ f (y (k + j)) * a) (fun _ ↦ mul_zero _)
      (degree_map_le.trans_lt hd)]
  simp only [map_sum, map_mul, coeff_map]

/-- Changing coefficient rings preserves a two-sided polynomial recurrence. -/
theorem TwoSidedPolynomialRecurrence.map {S : Type*} [CommRing S] {y : ℤ → R}
    {P : R[X]} (hy : TwoSidedPolynomialRecurrence y P) (f : R →+* S) :
    TwoSidedPolynomialRecurrence (fun k ↦ f (y k)) (P.map f) := by
  intro k
  rw [← map_twoSidedRecurrence_value, hy k, map_zero]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem shift_eq_zero {w : ℤ → K} (h : sequenceShift w = 0) : w = 0 := by
  funext k
  have := congrFun h (k - 1)
  simpa [sequenceShift] using this

/-- The minimal polynomial of a two-sided sequence does not vanish at zero. -/
theorem IsMinimalPolynomial.coeff_zero_ne_zero {y : ℤ → K} {P : K[X]}
    (hP : IsMinimalPolynomial y P) : P.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨Q, hQ⟩ : X ∣ P := X_dvd_iff.mpr h0
  have hQrec : TwoSidedPolynomialRecurrence y Q := by
    have hy := twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1
    rw [hQ, map_mul, Module.End.mul_apply, aeval_X] at hy
    exact twoSidedPolynomialRecurrence_iff_aeval.mpr (shift_eq_zero hy)
  have hdvd := hP.2.2 Q hQrec
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP.1.ne_zero hQ
  have hle := natDegree_le_of_dvd hdvd hQ0
  rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hle
  omega

/-- A polynomial of degree below `d` annihilating `y` vanishes if some `d × d` Hankel matrix of
`y` is nonsingular. -/
theorem eq_zero_of_twoSidedHankel_det_ne_zero {y : ℤ → K} {R : K[X]} {k : ℤ} {d : ℕ}
    (hdet : (twoSidedHankel y k d).det ≠ 0) (hR : TwoSidedPolynomialRecurrence y R)
    (hRd : R.degree < d) : R = 0 := by
  classical
  let g : Fin d → K := fun j ↦ R.coeff j.val
  have hg : (twoSidedHankel y k d).mulVec g = 0 := by
    funext i
    have h := hR (k + i)
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + i + j) * a) (fun _ ↦ mul_zero _) hRd] at h
    simp only [Matrix.mulVec, dotProduct, twoSidedHankel, Matrix.of_apply, Pi.zero_apply, g]
    rw [← h]
  have hg0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hg
  ext j
  by_cases hj : j < d
  · have := congrFun hg0 ⟨j, hj⟩
    simpa [g] using this
  · rw [coeff_eq_zero_of_degree_lt (hRd.trans_le (by exact_mod_cast not_lt.mp hj)),
      coeff_zero]

/-- Minimality is preserved by an extension of the coefficient field. -/
theorem IsMinimalPolynomial.map {L : Type*} [Field L] (φ : K →+* L) {y : ℤ → K} {P : K[X]}
    (h : IsMinimalPolynomial y P) : IsMinimalPolynomial (fun k ↦ φ (y k)) (P.map φ) := by
  classical
  have hPm : (P.map φ).Monic := h.1.map φ
  refine ⟨hPm, h.2.1.map φ, ?_⟩
  intro Q hQ
  by_cases hd : P.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero h.1 hd, Polynomial.map_one]; exact one_dvd _
  have hdeg : (P.map φ).natDegree = P.natDegree := natDegree_map_eq_of_injective φ.injective P
  have hRrec : TwoSidedPolynomialRecurrence (fun k ↦ φ (y k)) (Q %ₘ P.map φ) := by
    have hsplit := modByMonic_add_div Q (P.map φ)
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ ⊢
    have hP' := twoSidedPolynomialRecurrence_iff_aeval.mp (h.2.1.map φ)
    rw [← hsplit, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply] at hQ
    have hcomm : aeval sequenceShift (P.map φ) (aeval sequenceShift (Q /ₘ P.map φ)
        (fun k ↦ φ (y k))) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hP',
        map_zero]
    rw [hcomm, add_zero] at hQ
    exact hQ
  have hdet : (twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree).det ≠ 0 := by
    have h0 := twoSidedHankel_det_ne_zero h (Nat.one_le_iff_ne_zero.mpr hd) 0
    have hmap : twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree =
        (twoSidedHankel y 0 P.natDegree).map φ := by
      ext i j; simp [twoSidedHankel]
    have := RingHom.map_det φ (twoSidedHankel y 0 P.natDegree)
    rw [hmap, show (twoSidedHankel y 0 P.natDegree).map φ =
      φ.mapMatrix (twoSidedHankel y 0 P.natDegree) from rfl, ← this]
    exact (map_ne_zero φ).mpr h0
  have hR0 := eq_zero_of_twoSidedHankel_det_ne_zero hdet hRrec
    (by rw [← hdeg]; exact (degree_modByMonic_lt Q hPm).trans_le degree_le_natDegree)
  exact (modByMonic_eq_zero_iff_dvd hPm).mp hR0

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.minimal_complex (C : CentralData S) : IsMinimalPolynomial C.yc C.Pc := by
  have := C.minimal.map (algebraMap ℚ ℂ)
  have h1 : C.yc = fun k ↦ algebraMap ℚ ℂ (C.y k) := by
    funext k; simp [CentralData.yc]
  rw [h1]; exact this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric
open scoped ComplexConjugate

/-- The maximum modulus principle for a polynomial on a closed disk. -/
theorem polynomial_norm_le_of_sphere (p : ℂ[X]) (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {B : ℝ}
    (hB : ∀ z : ℂ, ‖z - z₀‖ = ρ → ‖p.eval z‖ ≤ B) {z : ℂ} (hz : ‖z - z₀‖ ≤ ρ) :
    ‖p.eval z‖ ≤ B := by
  have hd : DiffContOnCl ℂ (fun w ↦ p.eval w) (ball z₀ ρ) :=
    (p.differentiable).diffContOnCl
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
  · intro w hw
    rw [frontier_ball z₀ hρ.ne'] at hw
    exact hB w (by simpa [dist_eq_norm] using hw)
  · rw [closure_ball z₀ hρ.ne']
    simpa [dist_eq_norm] using hz

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem CentralData.Pc_eval_zero_ne (C : CentralData S) : C.Pc.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact C.minimal_complex.coeff_zero_ne_zero

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem sharp_coeff_ne_zero {n : ℕ} (hn : 0 < n) {μ : ℂ} (hμ : μ ≠ 0) :
    ((n : ℂ) - xCoord n μ)⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro h
  have hx : xCoord n μ = n := by linear_combination -h
  unfold xCoord at hx
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases h1 : (1 : ℂ) - μ = 0
  · rw [h1, div_zero] at hx; exact hn' hx.symm
  · rw [div_eq_iff h1] at hx
    have : (n : ℂ) * (2 * μ) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp this with h | h
    · exact hn' h
    · exact hμ (by linear_combination h / 2)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem lam_mem (i : Fin F.K) : F.lam i ∈ C.Pc.roots.filter (fun a ↦ η < rootDrift a) := by
  rw [← F.lam_spec]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)

theorem lam_ne_zero (i : Fin F.K) : F.lam i ≠ 0 := by
  intro h
  have := (Multiset.mem_filter.mp (F.lam_mem i)).1
  rw [h] at this
  exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp this)

theorem drift_lam (i : Fin F.K) : η < rootDrift (F.lam i) :=
  (Multiset.mem_filter.mp (F.lam_mem i)).2

end FilterData

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem lam_ne_one (i : Fin F.K) : F.lam i ≠ 1 := by
  intro h
  have := F.drift_lam i
  rw [h, rootDrift, norm_one, Real.log_one, abs_zero] at this
  linarith [F.eta_pos]

end FilterData

end SymBoolFunc

end

section

namespace SymBoolFunc

open Complex Set intervalIntegral

open scoped Interval Real

theorem mem_rectBdry_bot {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    (x : ℂ) + z.im * I ∈ rectBdry z w := Or.inl ⟨Or.inl (by simp), by simpa using hx⟩

theorem mem_rectBdry_top {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    (x : ℂ) + w.im * I ∈ rectBdry z w := Or.inl ⟨Or.inr (by simp), by simpa using hx⟩

theorem mem_rectBdry_right {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    (w.re : ℂ) + y * I ∈ rectBdry z w := Or.inr ⟨Or.inr (by simp), by simpa using hy⟩

theorem mem_rectBdry_left {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    (z.re : ℂ) + y * I ∈ rectBdry z w := Or.inr ⟨Or.inl (by simp), by simpa using hy⟩

theorem rectBdry_subset {z w : ℂ} : rectBdry z w ⊆ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
  intro ζ hζ
  rcases hζ with ⟨h | h, hr⟩ | ⟨h | h, hi⟩
  · exact ⟨hr, show ζ.im ∈ [[z.im, w.im]] by rw [h]; exact left_mem_uIcc⟩
  · exact ⟨hr, show ζ.im ∈ [[z.im, w.im]] by rw [h]; exact right_mem_uIcc⟩
  · exact ⟨show ζ.re ∈ [[z.re, w.re]] by rw [h]; exact left_mem_uIcc, hi⟩
  · exact ⟨show ζ.re ∈ [[z.re, w.re]] by rw [h]; exact right_mem_uIcc, hi⟩

theorem rectIntegral_const_mul (a : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectIntegral (fun ζ ↦ a * f ζ) z w = a * rectIntegral f z w := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

theorem InRect.not_mem_bdry {z w ζ : ℂ} (h : InRect z w ζ) : ζ ∉ rectBdry z w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rintro (⟨h | h, -⟩ | ⟨h | h, -⟩) <;> linarith

theorem InRect.mem_rectSet {z w ζ : ℂ} (h : InRect z w ζ) : ζ ∈ rectSet z w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_⟩
  · change ζ.re ∈ [[z.re, w.re]]
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨h1.le, h2.le⟩
  · change ζ.im ∈ [[z.im, w.im]]
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨h3.le, h4.le⟩

theorem IsInsidePt.ne_on_bdry {φ : ℂ → ℂ} {z w c : ℂ} (h : IsInsidePt φ z w c) :
    ∀ ζ ∈ rectBdry z w, φ ζ ≠ c := by
  obtain ⟨ζc, hin, -, -, hne⟩ := h
  intro ζ hζ
  exact hne ζ (rectBdry_subset hζ) fun h ↦ hin.not_mem_bdry (h ▸ hζ)

section Pull2

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

/-- The trivial bound for a rectangle integral. -/
theorem norm_rectIntegral_le {f : ℂ → ℂ} {z w : ℂ} {B : ℝ}
    (hB : ∀ ζ ∈ rectBdry z w, ‖f ζ‖ ≤ B) :
    ‖rectIntegral f z w‖ ≤ (2 * |w.re - z.re| + 2 * |w.im - z.im|) * B := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := z.re) (b := w.re)
    (f := fun x : ℝ ↦ f (x + z.im * I)) (C := B) fun x hx ↦ hB _ (mem_rectBdry_bot
      (Set.uIoc_subset_uIcc hx))
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := z.re) (b := w.re)
    (f := fun x : ℝ ↦ f (x + w.im * I)) (C := B) fun x hx ↦ hB _ (mem_rectBdry_top
      (Set.uIoc_subset_uIcc hx))
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := z.im) (b := w.im)
    (f := fun y : ℝ ↦ f (w.re + y * I)) (C := B) fun y hy ↦ hB _ (mem_rectBdry_right
      (Set.uIoc_subset_uIcc hy))
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := z.im) (b := w.im)
    (f := fun y : ℝ ↦ f (z.re + y * I)) (C := B) fun y hy ↦ hB _ (mem_rectBdry_left
      (Set.uIoc_subset_uIcc hy))
  unfold rectIntegral
  calc _ ≤ ‖∫ x : ℝ in z.re..w.re, f (x + z.im * I)‖ + ‖∫ x : ℝ in z.re..w.re, f (x + w.im * I)‖ +
        ‖I * ∫ y : ℝ in z.im..w.im, f (w.re + y * I)‖ +
        ‖I * ∫ y : ℝ in z.im..w.im, f (z.re + y * I)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    _ ≤ B * |w.re - z.re| + B * |w.re - z.re| + B * |w.im - z.im| + B * |w.im - z.im| := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
        linarith
    _ = _ := by ring

end Pull2

open Polynomial in
theorem eval_rootProd (s : Multiset ℂ) (ξ : ℂ) :
    (rootProd s).eval ξ = (s.map fun c ↦ ξ - c).prod := by
  rw [rootProd, eval_multiset_prod, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl fun c _ ↦ ?_; simp

theorem eval_rootProd_ne_zero {s : Multiset ℂ} {ξ : ℂ} (h : ∀ c ∈ s, ξ ≠ c) :
    (rootProd s).eval ξ ≠ 0 := by
  rw [eval_rootProd]
  refine Multiset.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨c, hc, hc0⟩ := Multiset.mem_map.mp h0
  exact h c hc (sub_eq_zero.mp hc0)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem powTestPoly_eval {n N : ℕ} (hn : 0 < n) (hN : N ≤ n) {z : ℂ} (hz : z ≠ 1) :
    (1 - z) ^ n * (powTestPoly n N).eval (xCoord n z) = z ^ N := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have e1 : xCoord n z - n = 2 * n * z / (1 - z) := by unfold xCoord; field_simp; ring
  have e2 : xCoord n z + n = 2 * n / (1 - z) := by unfold xCoord; field_simp; ring
  have hp1 : (1 - z) ^ n = (1 - z) ^ N * (1 - z) ^ (n - N) := by
    rw [← pow_add, Nat.add_sub_cancel' hN]
  have hp2 : (2 * (n : ℂ)) ^ n = (2 * n) ^ N * (2 * n) ^ (n - N) := by
    rw [← pow_add, Nat.add_sub_cancel' hN]
  simp only [powTestPoly, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X]
  rw [e1, e2, hp1, hp2, div_pow, div_pow, mul_pow (2 * (n : ℂ)) z N]
  field_simp

end SymBoolFunc

end

section

namespace SymBoolFunc

open Complex

open scoped Real

theorem exp_ne_neg_one_of_small {ζ : ℂ} (h : ‖ζ‖ < 1 / 2) : -Complex.exp ζ ≠ 1 := by
  intro h1
  have h2 : Complex.exp ζ = -1 := by linear_combination -h1
  have h3 := Complex.norm_exp_sub_one_le (x := ζ) (by linarith)
  rw [h2] at h3
  norm_num at h3
  linarith

theorem one_add_exp_ne_zero_of_small {ζ : ℂ} (h : ‖ζ‖ < 1 / 2) : 1 + Complex.exp ζ ≠ 0 := by
  intro h1; apply exp_ne_neg_one_of_small h; linear_combination -h1

theorem coordMap_eq (n : ℕ) (ζ : ℂ) :
    coordMap n ζ = n * (1 - Complex.exp ζ) / (1 + Complex.exp ζ) := by
  unfold coordMap xCoord; congr 1; ring

theorem hasDerivAt_coordMap (n : ℕ) {ζ : ℂ} (h : 1 + Complex.exp ζ ≠ 0) :
    HasDerivAt (coordMap n)
      (-(2 * n * Complex.exp ζ) / (1 + Complex.exp ζ) ^ 2) ζ := by
  have h1 := (((Complex.hasDerivAt_exp ζ).const_sub 1).const_mul (n : ℂ)).div
    ((Complex.hasDerivAt_exp ζ).const_add 1) h
  have heq : (fun w ↦ (n : ℂ) * (1 - Complex.exp w) / (1 + Complex.exp w)) =ᶠ[nhds ζ]
      coordMap n := by
    have hopen : IsOpen {w : ℂ | 1 + Complex.exp w ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds h] with w hw
    rw [coordMap_eq]
  convert h1.congr_of_eventuallyEq heq.symm using 1 <;> try with_reducible_and_instances rfl
  field_simp
  ring

theorem differentiableOn_coordMap (n : ℕ) :
    DifferentiableOn ℂ (coordMap n) (Metric.ball 0 (1 / 2)) := fun ζ hζ ↦
  (hasDerivAt_coordMap n (one_add_exp_ne_zero_of_small (by simpa using hζ))).differentiableAt
    |>.differentiableWithinAt

theorem norm_exp_sub_one_small {ζ : ℂ} (h : ‖ζ‖ ≤ 1 / 8) : ‖Complex.exp ζ - 1‖ ≤ 1 / 4 := by
  have := Complex.norm_exp_sub_one_le (x := ζ) (by linarith); linarith

theorem norm_one_add_exp_bounds {ζ : ℂ} (h : ‖ζ‖ ≤ 1 / 8) :
    1.75 ≤ ‖1 + Complex.exp ζ‖ ∧ ‖1 + Complex.exp ζ‖ ≤ 2.25 := by
  have h1 := norm_exp_sub_one_small h
  have e : 1 + Complex.exp ζ = 2 + (Complex.exp ζ - 1) := by ring
  rw [e]
  constructor
  · have := norm_sub_norm_le (2 : ℂ) (-(Complex.exp ζ - 1))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_two] at this; linarith
  · exact (norm_add_le _ _).trans (by rw [Complex.norm_two]; linarith)

theorem norm_deriv_coordMap_le {n : ℕ} {ζ : ℂ} (h : ‖ζ‖ ≤ 1 / 8) :
    ‖deriv (coordMap n) ζ‖ ≤ n := by
  obtain ⟨h1, h2⟩ := norm_one_add_exp_bounds h
  have hne : 1 + Complex.exp ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1; linarith
  rw [(hasDerivAt_coordMap n hne).deriv, norm_div, norm_neg, norm_pow, norm_mul, norm_mul,
    Complex.norm_two, Complex.norm_natCast]
  have he : ‖Complex.exp ζ‖ ≤ 1.25 := by
    have := norm_exp_sub_one_small h
    have := norm_le_norm_add_norm_sub' (Complex.exp ζ) 1
    rw [norm_one] at this; linarith
  rw [div_le_iff₀ (by positivity)]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (1.75 : ℝ) ^ 2 ≤ ‖1 + Complex.exp ζ‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  nlinarith [mul_le_mul_of_nonneg_left h3 hn, mul_le_mul_of_nonneg_left he hn]

theorem deriv_coordMap_ne_zero {n : ℕ} (hn : 0 < n) {ζ : ℂ} (h : ‖ζ‖ < 1 / 2) :
    deriv (coordMap n) ζ ≠ 0 := by
  have hne := one_add_exp_ne_zero_of_small h
  rw [(hasDerivAt_coordMap n hne).deriv]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hn')
    (Complex.exp_ne_zero _))) (pow_ne_zero _ hne)

theorem coordMap_eq_tanh {n : ℕ} {ζ : ℂ} (h : -Complex.exp ζ ≠ 1) :
    coordMap n ζ = -(n : ℂ) * Complex.tanh (ζ / 2) := xCoord_neg_exp n h

/-- `|U_N(φ(ζ))| ≤ e^{|N - n/2| η} (2 cos(θ/2))^{-n}` on `|Re ζ| ≤ η`, `|Im ζ| ≤ θ`. -/
theorem norm_powTestPoly_coordMap_le {n N : ℕ} (hn : 0 < n) (hN : N ≤ n) {ζ : ℂ} {η θ : ℝ}
    (hre : |ζ.re| ≤ η) (him : |ζ.im| ≤ θ) (hθ : θ < π) (h1 : -Complex.exp ζ ≠ 1) :
    ‖(powTestPoly n N).eval (coordMap n ζ)‖ ≤
      Real.exp (|(N : ℝ) - n / 2| * η) * ((2 * Real.cos (θ / 2)) ^ n)⁻¹ := by
  have hU := powTestPoly_eval hn hN h1
  have hne : ‖1 - -Complex.exp ζ‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact sub_ne_zero.mpr (Ne.symm h1)
  have hval : ‖(powTestPoly n N).eval (coordMap n ζ)‖ =
      ‖-Complex.exp ζ‖ ^ N * (‖1 - -Complex.exp ζ‖ ^ n)⁻¹ := by
    have := congrArg norm hU
    rw [norm_mul, norm_pow, norm_pow] at this
    rw [coordMap, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hne), mul_comm, this]
  rw [hval, norm_neg, Complex.norm_exp, norm_one_add_exp, mul_pow, mul_inv, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_neg, ← Real.exp_add]
  have hw := weightS_pow_inv_le_of_near n (ρ := ζ.re) him hθ
  rw [show (⟨ζ.re, ζ.im⟩ : ℂ) = ζ from Complex.eta ζ] at hw
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) hw
    (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) _)) (Real.exp_pos _).le
  have : (N : ℝ) * ζ.re + -(n * (ζ.re / 2)) = ((N : ℝ) - n / 2) * ζ.re := by ring
  rw [this]
  calc ((N : ℝ) - n / 2) * ζ.re ≤ |((N : ℝ) - n / 2) * ζ.re| := le_abs_self _
    _ = |(N : ℝ) - n / 2| * |ζ.re| := abs_mul _ _
    _ ≤ |(N : ℝ) - n / 2| * η := mul_le_mul_of_nonneg_left hre (abs_nonneg _)

/-- An inner root is an inside point of the contour `φ(∂R)`. -/
theorem isInsidePt_coordMap {n : ℕ} (hn : 0 < n) {z w : ℂ}
    (hsmall : ∀ ζ ∈ rectSet z w, ‖ζ‖ ≤ 1 / 8) {lam : ℂ} (hlam0 : lam ≠ 0)
    (hin : InRect z w (rootZeta lam)) : IsInsidePt (coordMap n) z w (xCoord n lam) := by
  have hc := hsmall _ hin.mem_rectSet
  refine ⟨rootZeta lam, hin, ?_, deriv_coordMap_ne_zero hn (by linarith), fun ζ hζ hne h ↦ ?_⟩
  · rw [coordMap, neg_exp_rootZeta hlam0]
  · have hz := hsmall ζ hζ
    have h1 : -Complex.exp ζ ≠ 1 := exp_ne_neg_one_of_small (by linarith)
    have h2 : lam ≠ 1 := by
      rw [← neg_exp_rootZeta hlam0]; exact exp_ne_neg_one_of_small (by linarith)
    have h3 : -Complex.exp ζ = lam := by
      have := congrArg (lamCoord n) h
      rwa [coordMap, lamCoord_xCoord hn h1, lamCoord_xCoord hn h2] at this
    have h4 : Complex.exp ζ = Complex.exp (rootZeta lam) := by
      have e := neg_exp_rootZeta hlam0
      linear_combination -h3 + e
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h4
    have hk0 : k = 0 := by
      have him : ζ.im = (rootZeta lam).im + k * (2 * π) := by
        have := congrArg Complex.im hk
        simpa using this
      have e1 : |ζ.im| ≤ 1 / 8 := (Complex.abs_im_le_norm ζ).trans hz
      have e2 : |(rootZeta lam).im| ≤ 1 / 8 := (Complex.abs_im_le_norm _).trans hc
      by_contra hk0
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have := Real.pi_gt_three
      have e3 : |ζ.im - (rootZeta lam).im| = |(k : ℝ)| * (2 * π) := by
        rw [him, show (rootZeta lam).im + (k : ℝ) * (2 * π) - (rootZeta lam).im =
          (k : ℝ) * (2 * π) by ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have e4 : |ζ.im - (rootZeta lam).im| ≤ 1 / 4 := by
        have := abs_sub (ζ.im) ((rootZeta lam).im); linarith
      nlinarith
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    exact hne hk

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

/-- The coordinate map is injective near `0`. -/
theorem coordMap_inj {n : ℕ} (hn : 0 < n) {ζ ζ' : ℂ} (h : ‖ζ‖ ≤ 1 / 8) (h' : ‖ζ'‖ ≤ 1 / 8)
    (he : coordMap n ζ = coordMap n ζ') : ζ = ζ' := by
  have h1 : -Complex.exp ζ ≠ 1 := exp_ne_neg_one_of_small (by linarith)
  have h1' : -Complex.exp ζ' ≠ 1 := exp_ne_neg_one_of_small (by linarith)
  have h3 : -Complex.exp ζ = -Complex.exp ζ' := by
    have := congrArg (lamCoord n) he
    rwa [coordMap, coordMap, lamCoord_xCoord hn h1, lamCoord_xCoord hn h1'] at this
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (neg_injective h3)
  have hk0 : k = 0 := by
    have him : ζ.im = ζ'.im + k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    have e1 : |ζ.im| ≤ 1 / 8 := (Complex.abs_im_le_norm ζ).trans h
    have e2 : |ζ'.im| ≤ 1 / 8 := (Complex.abs_im_le_norm ζ').trans h'
    by_contra hk0
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have := Real.pi_gt_three
    have e3 : |ζ.im - ζ'.im| = |(k : ℝ)| * (2 * π) := by
      rw [him, show ζ'.im + (k : ℝ) * (2 * π) - ζ'.im = (k : ℝ) * (2 * π) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have e4 : |ζ.im - ζ'.im| ≤ 1 / 4 := by
      have := abs_sub ζ.im ζ'.im; linarith
    nlinarith
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  exact hk

theorem mem_rectSet_iff {z w ζ : ℂ} (h1 : z.re ≤ w.re) (h2 : z.im ≤ w.im) :
    ζ ∈ rectSet z w ↔ z.re ≤ ζ.re ∧ ζ.re ≤ w.re ∧ z.im ≤ ζ.im ∧ ζ.im ≤ w.im := by
  rw [rectSet, Complex.mem_reProdIm, Set.uIcc_of_le h1, Set.uIcc_of_le h2, Set.mem_Icc,
    Set.mem_Icc, and_assoc]

theorem rectBdry_subset_rectSet {z w : ℂ} : rectBdry z w ⊆ rectSet z w := rectBdry_subset

theorem sharpPoly_eval (n : ℕ) {K : ℕ} (μ : Fin K → ℂ) (x : ℂ) :
    (sharpPoly n μ).eval x = ∏ i, (x - xCoord n (μ i)) / (n - xCoord n (μ i)) := by
  rw [sharpPoly, eval_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [div_eq_inv_mul]

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem norm_coordMap_le {n : ℕ} {ζ : ℂ} (h : ‖ζ‖ ≤ 1 / 5) :
    ‖coordMap n ζ‖ ≤ 0.52 * n * ‖ζ‖ := by
  have h1 : -Complex.exp ζ ≠ 1 := exp_ne_neg_one_of_small (by linarith)
  rw [coordMap_eq_tanh h1]
  have := (tanh_lipschitz_near_zero n h (by simp : ‖(0 : ℂ)‖ ≤ 1 / 5)).2
  rw [zero_div, Complex.tanh_zero, mul_zero, sub_zero, sub_zero] at this
  rwa [neg_mul, norm_neg]

theorem norm_le_of_mem_rect {η θ : ℝ} (hη : 0 ≤ η) (hθ : 0 ≤ θ) {ζ : ℂ}
    (h : ζ ∈ rectSet ⟨-η, -θ⟩ ⟨η, θ⟩) : |ζ.re| ≤ η ∧ |ζ.im| ≤ θ ∧ ‖ζ‖ ≤ η + θ := by
  rw [mem_rectSet_iff (by change -η ≤ η; linarith) (by change -θ ≤ θ; linarith)] at h
  obtain ⟨a1, a2, a3, a4⟩ := h
  have e1 : |ζ.re| ≤ η := abs_le.mpr ⟨a1, a2⟩
  have e2 : |ζ.im| ≤ θ := abs_le.mpr ⟨a3, a4⟩
  exact ⟨e1, e2, (Complex.norm_le_abs_re_add_abs_im ζ).trans (add_le_add e1 e2)⟩

theorem rootProd_add (s t : Multiset ℂ) : rootProd (s + t) = rootProd s * rootProd t := by
  simp [rootProd, Multiset.map_add, Multiset.prod_add]

/-- The denominator `V = 𝒞♯ Ω_out` of Hermite's formula does not vanish on `φ(R)`: removed roots
have drift above `η`, and outer roots lie outside the rectangle. -/
theorem contour_V_ne_zero (F : FilterData C W η) (hn : 0 < n) {θ : ℝ} (hθ0 : 0 < θ)
    (hηθ : η + θ ≤ 1 / 16) {Nout : Multiset ℂ}
    (hout : ∀ a ∈ Nout, a ≠ 0 ∧ rootZeta a ∉ rectSet ⟨-η, -θ⟩ ⟨η, θ⟩ ∧ ‖rootZeta a‖ ≤ 1 / 8)
    {ζ : ℂ} (hζ : ζ ∈ rectSet ⟨-η, -θ⟩ ⟨η, θ⟩) :
    (F.Csharp * rootProd (Nout.map (xCoord n))).eval (coordMap n ζ) ≠ 0 := by
  have hη0 := F.eta_pos
  have hrect := norm_le_of_mem_rect hη0.le hθ0.le hζ
  have hz8 : ‖ζ‖ ≤ 1 / 8 := hrect.2.2.trans (by linarith)
  have h1 : -Complex.exp ζ ≠ 1 := exp_ne_neg_one_of_small (by linarith)
  rw [eval_mul]
  refine mul_ne_zero ?_ ?_
  · rw [FilterData.Csharp, sharpPoly_eval]
    refine prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (sub_ne_zero.mpr fun he ↦ ?_) ?_
    · have := congrArg (lamCoord n) he
      rw [coordMap, lamCoord_xCoord hn h1, lamCoord_xCoord hn (F.lam_ne_one i)] at this
      have hd := F.drift_lam i
      rw [← this, rootDrift, norm_neg, Complex.norm_exp, Real.log_exp] at hd
      linarith [hrect.1]
    · exact fun h0 ↦ sharp_coeff_ne_zero hn (F.lam_ne_zero i) (by rw [h0, inv_zero])
  · refine eval_rootProd_ne_zero fun c hc ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
    intro he
    obtain ⟨ha0, hans, ha8⟩ := hout a ha
    have e : coordMap n (rootZeta a) = xCoord n a := by rw [coordMap, neg_exp_rootZeta ha0]
    rw [← e] at he
    exact hans (coordMap_inj hn hz8 ha8 he ▸ hζ)

/-- Step 3 of Lemma `lem:root-count`: Hermite's exterior formula `eq:hermite-exterior` on the
contour `Γ = φ(∂R)` and the maximum principle bound the interpolant `G = 𝒟♯ Ω_out ϖ` on the disk
`|x| ≤ x₀`, given the product estimate `eq:product-estimate` in the form `hratio`. -/
theorem interpolant_bound__sol (F : FilterData C W η) (hn : 0 < n) {θ x₀ Rb : ℝ} (hθ0 : 0 < θ)
    (hηθ : η + θ ≤ 1 / 16) {Nin Nout : Multiset ℂ}
    (hin : ∀ a ∈ Nin, a ≠ 0 ∧ InRect ⟨-η, -θ⟩ ⟨η, θ⟩ (rootZeta a))
    (hout : ∀ a ∈ Nout, a ≠ 0 ∧ rootZeta a ∉ rectSet ⟨-η, -θ⟩ ⟨η, θ⟩ ∧ ‖rootZeta a‖ ≤ 1 / 8)
    {N : ℕ} (hN : N ≤ n) {ϖ Wp : ℂ[X]}
    (hherm : powTestPoly n N = ϖ * (F.Csharp * rootProd (Nout.map (xCoord n))) +
      rootProd (Nin.map (xCoord n)) * Wp)
    (hϖ : ϖ.natDegree < Multiset.card Nin) (hx₀ : n * (η + θ) ≤ x₀) (hRb : 0 ≤ Rb)
    (hratio : ∀ ζ ∈ rectBdry ⟨-η, -θ⟩ ⟨η, θ⟩, ∀ x : ℂ, ‖x‖ = x₀ →
      ‖F.Dsharp.eval x * (rootProd ((Nin + Nout).map (xCoord n))).eval x‖ ≤
        Rb * ‖F.Csharp.eval (coordMap n ζ) *
          (rootProd ((Nin + Nout).map (xCoord n))).eval (coordMap n ζ)‖) :
    ∀ x : ℂ, ‖x‖ ≤ x₀ → ‖(F.Dsharp * rootProd (Nout.map (xCoord n)) * ϖ).eval x‖ ≤
      2 * Rb * (Real.exp (|(N : ℝ) - n / 2| * η) * ((2 * Real.cos (θ / 2)) ^ n)⁻¹) := by
  have hη0 := F.eta_pos
  set z : ℂ := ⟨-η, -θ⟩ with hz
  set w : ℂ := ⟨η, θ⟩ with hw
  have hzw1 : z.re ≤ w.re := by change -η ≤ η; linarith
  have hzw2 : z.im ≤ w.im := by change -θ ≤ θ; linarith
  have hrect : ∀ ζ ∈ rectSet z w, |ζ.re| ≤ η ∧ |ζ.im| ≤ θ ∧ ‖ζ‖ ≤ η + θ :=
    fun ζ hζ ↦ norm_le_of_mem_rect hη0.le hθ0.le hζ
  have hsm8 : ∀ ζ ∈ rectSet z w, ‖ζ‖ ≤ 1 / 8 := fun ζ hζ ↦ (hrect ζ hζ).2.2.trans (by linarith)
  have hR : rectSet z w ⊆ Metric.ball 0 (1 / 2) := fun ζ hζ ↦ by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hsm8 ζ hζ]
  set Ωin := rootProd (Nin.map (xCoord n)) with hΩin
  set Ωout := rootProd (Nout.map (xCoord n)) with hΩout
  set V := F.Csharp * Ωout with hVdef
  set Ub := Real.exp (|(N : ℝ) - n / 2| * η) * ((2 * Real.cos (θ / 2)) ^ n)⁻¹ with hUb
  have hs : ∀ c ∈ Nin.map (xCoord n), IsInsidePt (coordMap n) z w c := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
    exact isInsidePt_coordMap hn hsm8 (hin a ha).1 (hin a ha).2
  have hV : ∀ ζ ∈ rectSet z w, V.eval (coordMap n ζ) ≠ 0 := fun ζ hζ ↦
    contour_V_ne_zero F hn hθ0 hηθ hout hζ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx₀pos : 0 < x₀ := lt_of_lt_of_le (by positivity) hx₀
  have hφx : ∀ ζ ∈ rectSet z w, ‖coordMap n ζ‖ ≤ 0.52 * x₀ := fun ζ hζ ↦ by
    have h1 := norm_coordMap_le (n := n) (by linarith [hsm8 ζ hζ] : ‖ζ‖ ≤ 1 / 5)
    have h2 := (hrect ζ hζ).2.2
    have h3 : (0.52 : ℝ) * n * ‖ζ‖ ≤ 0.52 * (n * (η + θ)) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    linarith
  have hsphere : ∀ x : ℂ, ‖x‖ = x₀ → ‖(F.Dsharp * Ωout * ϖ).eval x‖ ≤ 2 * Rb * Ub := by
    intro x hx
    have hxφ : ∀ ζ ∈ rectSet z w, coordMap n ζ ≠ x := fun ζ hζ he ↦ by
      have := hφx ζ hζ
      rw [he, hx] at this
      linarith
    have hherm' := exterior_hermite Metric.isOpen_ball (differentiableOn_coordMap n) hR hs
      (by rwa [Multiset.card_map]) hherm hV hxφ
    set Fx : ℂ → ℂ := fun ξ ↦ (powTestPoly n N).eval ξ / (V.eval ξ * Ωin.eval ξ * (ξ - x))
      with hFx
    set c0 : ℂ := F.Dsharp.eval x * Ωout.eval x * Ωin.eval x with hc0
    have hG : (F.Dsharp * Ωout * ϖ).eval x = -(1 / (2 * π * Complex.I)) *
        rectIntegral (fun ζ ↦ c0 * (Fx (coordMap n ζ) * deriv (coordMap n) ζ)) z w := by
      rw [rectIntegral_const_mul, eval_mul, eval_mul, hherm', pullIntegral]
      rw [← hΩin]
      ring
    -- the pointwise bound
    have hpt : ∀ ζ ∈ rectBdry z w, ‖c0 * (Fx (coordMap n ζ) * deriv (coordMap n) ζ)‖ ≤
        Rb * Ub * n / (0.48 * x₀) := by
      intro ζ hζ
      have hζs := rectBdry_subset_rectSet hζ
      set ξ := coordMap n ζ with hξ
      have hVξ := hV ζ hζs
      have hΩξ : Ωin.eval ξ ≠ 0 :=
        eval_rootProd_ne_zero fun c hc ↦ (hs c hc).ne_on_bdry ζ hζ
      have hξx : 0.48 * x₀ ≤ ‖ξ - x‖ := by
        have := norm_sub_norm_le x ξ
        rw [norm_sub_rev] at this
        linarith [hφx ζ hζs]
      have hc0le : ‖c0‖ ≤ Rb * ‖V.eval ξ * Ωin.eval ξ‖ := by
        have h := hratio ζ hζ x hx
        rw [Multiset.map_add, rootProd_add, eval_mul, eval_mul] at h
        have e1 : c0 = F.Dsharp.eval x * (Ωin.eval x * Ωout.eval x) := by rw [hc0]; ring
        have e2 : V.eval ξ * Ωin.eval ξ = F.Csharp.eval ξ * (Ωin.eval ξ * Ωout.eval ξ) := by
          rw [hVdef, eval_mul]; ring
        rw [e1, e2]; exact h
      have hU := norm_powTestPoly_coordMap_le (η := η) (θ := θ) hn hN (hrect ζ hζs).1
        (hrect ζ hζs).2.1 (by linarith [Real.pi_gt_three])
        (exp_ne_neg_one_of_small (by linarith [hsm8 ζ hζs]))
      have hd := norm_deriv_coordMap_le (n := n) (hsm8 ζ hζs)
      have hden : 0 < ‖V.eval ξ * Ωin.eval ξ‖ := norm_pos_iff.mpr (mul_ne_zero hVξ hΩξ)
      have hFxe : ‖c0 * (Fx ξ * deriv (coordMap n) ζ)‖ =
          ‖c0‖ / ‖V.eval ξ * Ωin.eval ξ‖ * (‖(powTestPoly n N).eval ξ‖ *
            ‖deriv (coordMap n) ζ‖ / ‖ξ - x‖) := by
        rw [hFx]
        simp only [norm_mul, norm_div]
        field_simp
      rw [hFxe]
      have hq : ‖c0‖ / ‖V.eval ξ * Ωin.eval ξ‖ ≤ Rb := by rwa [div_le_iff₀ hden]
      have hq0 : 0 ≤ ‖c0‖ / ‖V.eval ξ * Ωin.eval ξ‖ := by positivity
      have hr : ‖(powTestPoly n N).eval ξ‖ * ‖deriv (coordMap n) ζ‖ / ‖ξ - x‖ ≤
          Ub * n / (0.48 * x₀) := by
        have hUb0 : 0 ≤ Ub := by
          rw [hUb]
          have : 0 < Real.cos (θ / 2) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          positivity
        calc ‖(powTestPoly n N).eval ξ‖ * ‖deriv (coordMap n) ζ‖ / ‖ξ - x‖
            ≤ Ub * n / ‖ξ - x‖ := by
              gcongr
          _ ≤ Ub * n / (0.48 * x₀) := by
              gcongr
      calc ‖c0‖ / ‖V.eval ξ * Ωin.eval ξ‖ * (‖(powTestPoly n N).eval ξ‖ *
            ‖deriv (coordMap n) ζ‖ / ‖ξ - x‖) ≤ Rb * (Ub * n / (0.48 * x₀)) :=
            mul_le_mul hq hr (by positivity) hRb
        _ = Rb * Ub * n / (0.48 * x₀) := by ring
    have hint := norm_rectIntegral_le hpt
    rw [hG, norm_mul, norm_neg, norm_div, norm_one]
    have hperim : 2 * |w.re - z.re| + 2 * |w.im - z.im| = 4 * (η + θ) := by
      change 2 * |η - -η| + 2 * |θ - -θ| = _
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    rw [hperim] at hint
    have h2π : ‖2 * (π : ℂ) * Complex.I‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [h2π]
    have hUb0 : 0 ≤ Ub := by
      rw [hUb]
      have : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      positivity
    have hπ := Real.pi_gt_three
    have key : 4 * (η + θ) * (Rb * Ub * n / (0.48 * x₀)) ≤ 2 * π * (2 * Rb * Ub) := by
      have e : 4 * (η + θ) * (Rb * Ub * n / (0.48 * x₀)) =
          (n * (η + θ) / x₀) * (Rb * Ub) * (4 / 0.48) := by field_simp
      rw [e]
      have h1 : n * (η + θ) / x₀ ≤ 1 := by rw [div_le_one hx₀pos]; exact hx₀
      have h2 : 0 ≤ Rb * Ub := by positivity
      have h3 : 0 ≤ n * (η + θ) / x₀ := by positivity
      nlinarith
    calc 1 / (2 * π) * ‖rectIntegral (fun ζ ↦ c0 * (Fx (coordMap n ζ) *
          deriv (coordMap n) ζ)) z w‖ ≤ 1 / (2 * π) * (4 * (η + θ) *
            (Rb * Ub * n / (0.48 * x₀))) := by gcongr
      _ ≤ 1 / (2 * π) * (2 * π * (2 * Rb * Ub)) := by gcongr
      _ = 2 * Rb * Ub := by field_simp
  intro x hx
  exact polynomial_norm_le_of_sphere _ 0 hx₀pos (fun y hy ↦ hsphere y (by simpa using hy))
    (by simpa using hx)

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.interpolant_bound__sol := @SymBoolFunc.interpolant_bound__sol
