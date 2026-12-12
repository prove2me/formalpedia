-- Prove2me | solution 1 for SymBoolFunc.contour_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:54:39.935259+00:00
-- url     : https://prove2.me/submissions/4384643f-4882-43dc-8da0-88005f18ab1a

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
import Theorems.hex_09.hex_4c.Thm_SymBoolFunc_product_estimate
import Theorems.hex_9c.hex_25.Thm_SymBoolFunc_removed_bound
import Theorems.hex_7f.hex_e3.Thm_SymBoolFunc_tanh_lipschitz_near_zero
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

protected theorem Multiset.norm_prod {α : Type*} [SeminormedCommRing α] [NormMulClass α]
    [NormOneClass α] (s : Multiset α) : ‖s.prod‖ = (s.map norm).prod :=
  map_multiset_prod (normHom.toMonoidHom : α →* ℝ) _

end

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

theorem neg_exp_rootZeta {lam : ℂ} (h : lam ≠ 0) : -Complex.exp (rootZeta lam) = lam := by
  rw [rootZeta, Complex.exp_log (neg_ne_zero.mpr h), neg_neg]

theorem rootDrift_eq (lam : ℂ) : rootDrift lam = |(rootZeta lam).re| := by
  rw [rootDrift, rootZeta, Complex.log_re, norm_neg]

theorem rootAngle_eq (lam : ℂ) : rootAngle lam = |(rootZeta lam).im| := by
  rw [rootAngle, rootZeta, Complex.log_im]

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

/-- Equation `eq:coordinate-tanh`: `x_λ = -n tanh(ζ/2)` for `λ = -e^ζ ≠ 1`. -/
theorem xCoord_neg_exp (n : ℕ) {ζ : ℂ} (h : -Complex.exp ζ ≠ 1) :
    xCoord n (-Complex.exp ζ) = -(n : ℂ) * Complex.tanh (ζ / 2) := by
  have h1 : Complex.exp ζ + 1 ≠ 0 := by
    intro h'; apply h; linear_combination -h'
  have h2 : (1 : ℂ) - -Complex.exp ζ ≠ 0 := by rw [sub_neg_eq_add, add_comm]; exact h1
  rw [tanh_half_eq h1, xCoord]
  field_simp
  ring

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

theorem rectBdry_subset {z w : ℂ} : rectBdry z w ⊆ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
  intro ζ hζ
  rcases hζ with ⟨h | h, hr⟩ | ⟨h | h, hi⟩
  · exact ⟨hr, show ζ.im ∈ [[z.im, w.im]] by rw [h]; exact left_mem_uIcc⟩
  · exact ⟨hr, show ζ.im ∈ [[z.im, w.im]] by rw [h]; exact right_mem_uIcc⟩
  · exact ⟨show ζ.re ∈ [[z.re, w.re]] by rw [h]; exact left_mem_uIcc, hi⟩
  · exact ⟨show ζ.re ∈ [[z.re, w.re]] by rw [h]; exact right_mem_uIcc, hi⟩

open Polynomial in
theorem eval_rootProd (s : Multiset ℂ) (ξ : ℂ) :
    (rootProd s).eval ξ = (s.map fun c ↦ ξ - c).prod := by
  rw [rootProd, eval_multiset_prod, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl fun c _ ↦ ?_; simp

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

theorem coordMap_eq_tanh {n : ℕ} {ζ : ℂ} (h : -Complex.exp ζ ≠ 1) :
    coordMap n ζ = -(n : ℂ) * Complex.tanh (ζ / 2) := xCoord_neg_exp n h

/-- The retained-factor denominator: `|ξ - x_λ| ≥ 0.48 n |ζ - ζ_λ|`. -/
theorem norm_coordMap_sub_ge {n : ℕ} {ζ ζ' : ℂ} (h : ‖ζ‖ ≤ 1 / 5) (h' : ‖ζ'‖ ≤ 1 / 5) :
    0.48 * n * ‖ζ - ζ'‖ ≤ ‖coordMap n ζ - coordMap n ζ'‖ := by
  have h1 : -Complex.exp ζ ≠ 1 := exp_ne_neg_one_of_small (by linarith)
  have h1' : -Complex.exp ζ' ≠ 1 := exp_ne_neg_one_of_small (by linarith)
  rw [coordMap_eq_tanh h1, coordMap_eq_tanh h1']
  have := (tanh_lipschitz_near_zero n h h').1
  rw [show -(n : ℂ) * Complex.tanh (ζ / 2) - -(n : ℂ) * Complex.tanh (ζ' / 2) =
    -((n : ℂ) * Complex.tanh (ζ / 2) - n * Complex.tanh (ζ' / 2)) by ring, norm_neg]
  exact this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

theorem norm_rootZeta_le (a : ℂ) : ‖rootZeta a‖ ≤ rootDrift a + rootAngle a := by
  rw [rootDrift_eq, rootAngle_eq]; exact Complex.norm_le_abs_re_add_abs_im _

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

/-- The product estimate `eq:product-estimate` for one contour point `ξ` and one `x`. -/
theorem ratio_le (F : FilterData C W η) (hn : 0 < n) {x ξ : ℂ} {Na Rs : Multiset ℂ}
    {p : ℂ → Prop} [DecidablePred p] {g : ℂ → ℝ} {c B : ℝ} (hc : 1 ≤ c)
    (hsub : Na + (univ.val.map F.lam).filter p ≤ Rs) (hg1 : ∀ a ∈ Rs, 1 ≤ g a)
    (hB : (Rs.map g).prod ≤ B) (hNa : ∀ a ∈ Na, ξ ≠ xCoord n a)
    (hfac : ∀ a ∈ Na, ‖x - xCoord n a‖ ≤ g a * ‖ξ - xCoord n a‖)
    (hlam : ∀ i, ξ ≠ xCoord n (F.lam i))
    (hrem1 : ∀ i, p (F.lam i) → ‖(x - xCoord n (F.mu i)) / (n - xCoord n (F.mu i))‖ ≤
        c * g (F.lam i) * ‖(ξ - xCoord n (F.lam i)) / (n - xCoord n (F.lam i))‖)
    (hrem2 : ∀ i, ¬ p (F.lam i) → ‖(x - xCoord n (F.mu i)) / (n - xCoord n (F.mu i))‖ ≤
        c * ‖(ξ - xCoord n (F.lam i)) / (n - xCoord n (F.lam i))‖) :
    ‖F.Dsharp.eval x * (rootProd (Na.map (xCoord n))).eval x‖ ≤
      c ^ F.K * B * ‖F.Csharp.eval ξ * (rootProd (Na.map (xCoord n))).eval ξ‖ := by
  set cf : Fin F.K → ℝ := fun i ↦ ‖(ξ - xCoord n (F.lam i)) / (n - xCoord n (F.lam i))‖
  have hcf : ∀ i, 0 < cf i := fun i ↦ by
    refine norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr (hlam i)) ?_)
    exact fun h0 ↦ sharp_coeff_ne_zero hn (F.lam_ne_zero i) (by rw [h0, inv_zero])
  set rem : Fin F.K → ℝ :=
    fun i ↦ ‖(x - xCoord n (F.mu i)) / (n - xCoord n (F.mu i))‖ / cf i
  set fac : ℂ → ℝ := fun a ↦ ‖x - xCoord n a‖ / ‖ξ - xCoord n a‖
  have hNa' : ∀ a ∈ Na, 0 < ‖ξ - xCoord n a‖ := fun a ha ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hNa a ha))
  have hpe := product_estimate F.lam p Rs Na g fac rem hc hsub hg1 hB
    (fun a _ ↦ by positivity) (fun a ha ↦ by
      rw [div_le_iff₀ (hNa' a ha)]; exact hfac a ha)
    (fun i ↦ by positivity)
    (fun i hi ↦ by rw [div_le_iff₀ (hcf i)]; exact hrem1 i hi)
    (fun i hi ↦ by rw [div_le_iff₀ (hcf i)]; exact hrem2 i hi)
  have hD : ‖F.Dsharp.eval x‖ = (∏ i, rem i) * ‖F.Csharp.eval ξ‖ := by
    rw [FilterData.Dsharp, FilterData.Csharp, sharpPoly_eval, sharpPoly_eval, norm_prod,
      norm_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    change _ = _ / cf i * cf i
    rw [div_mul_cancel₀ _ (hcf i).ne']
  have hΩ : ‖(rootProd (Na.map (xCoord n))).eval x‖ =
      (Na.map fac).prod * ‖(rootProd (Na.map (xCoord n))).eval ξ‖ := by
    rw [eval_rootProd, eval_rootProd, Multiset.norm_prod, Multiset.norm_prod, Multiset.map_map,
      Multiset.map_map, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun a ha ↦ ?_
    simp only [Function.comp_apply, fac]
    rw [div_mul_cancel₀ _ (hNa' a ha).ne']
  rw [norm_mul, norm_mul, hD, hΩ]
  have h0 : 0 ≤ ‖F.Csharp.eval ξ‖ * ‖(rootProd (Na.map (xCoord n))).eval ξ‖ := by positivity
  calc (∏ i, rem i) * ‖F.Csharp.eval ξ‖ * ((Na.map fac).prod *
        ‖(rootProd (Na.map (xCoord n))).eval ξ‖)
      = ((∏ i, rem i) * (Na.map fac).prod) *
          (‖F.Csharp.eval ξ‖ * ‖(rootProd (Na.map (xCoord n))).eval ξ‖) := by ring
    _ ≤ (c ^ F.K * B) * (‖F.Csharp.eval ξ‖ * ‖(rootProd (Na.map (xCoord n))).eval ξ‖) :=
        mul_le_mul_of_nonneg_right hpe h0
    _ = _ := by ring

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

/-- The product estimate `eq:product-estimate` on the contour, for retained roots `Na` of angle
below `α₂`, given the separation `eq:rectangle-separation`. -/
theorem contour_ratio__sol (F : FilterData C W η) (hn : 0 < n) {θ α α₂ τ h : ℝ}
    (hτ : 0 < τ) (hθ0 : 0 < θ) (hητ : η ≤ τ / 4) (hθα : θ ≤ α₂ - 8 * τ) (h16 : 16 * τ ≤ α₂)
    (hαα : α ≤ α₂) (hα₂κ : α₂ ≤ 2.02 * W.kappa) (hσ1 : W.sigma ≤ 1) (hh : 0 < h)
    {Na : Multiset ℂ}
    (hNa : ∀ a ∈ Na, a ∈ C.Pc.roots ∧ rootAngle a < α₂ ∧ rootDrift a ≤ η)
    (hNaR : Na ≤ C.Pc.roots.filter (fun a ↦ rootDrift a ≤ η))
    (hsep : ∀ ζ ∈ rectBdry ⟨-η, -θ⟩ ⟨η, θ⟩, h ^ Multiset.card (sepRoots C.Pc α₂) ≤
      ((sepRoots C.Pc α₂).map fun a ↦ ‖ζ - rootZeta a‖).prod) :
    ∀ ζ ∈ rectBdry ⟨-η, -θ⟩ ⟨η, θ⟩, ∀ x : ℂ, ‖x‖ = 4 / 3 * n * α →
      ‖F.Dsharp.eval x * (rootProd (Na.map (xCoord n))).eval x‖ ≤
        (8 * W.sigma / τ) ^ F.K * (5 * α₂ / h) ^ Multiset.card (sepRoots C.Pc α₂) *
        ‖F.Csharp.eval (coordMap n ζ) * (rootProd (Na.map (xCoord n))).eval (coordMap n ζ)‖ := by
  intro ζ hζ x hx
  have hη0 := F.eta_pos
  have hζs := rectBdry_subset_rectSet hζ
  obtain ⟨hre, him, hnorm⟩ := norm_le_of_mem_rect hη0.le hθ0.le hζs
  set Rs := sepRoots C.Pc α₂ with hRs
  set σ := W.sigma with hσdef
  have hσκ : σ = 128 * W.kappa := rfl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz8 : ‖ζ‖ ≤ 1 / 8 := by linarith
  have h1ζ : -Complex.exp ζ ≠ 1 := exp_ne_neg_one_of_small (by linarith)
  have hσ8 : 8 * τ ≤ σ := by linarith
  have hroot0 : ∀ a ∈ C.Pc.roots, a ≠ 0 := fun a ha h0 ↦ by
    subst h0; exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp ha).eq_zero
  have hRmem : ∀ a ∈ Rs, a ∈ C.Pc.roots ∧ rootAngle a < α₂ ∧ rootDrift a ≤ 2 * α₂ :=
    fun a ha ↦ by
      obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp ha
      exact ⟨h1, h2⟩
  have hRpos : ∀ a ∈ Rs, 0 < ‖ζ - rootZeta a‖ := by
    intro a ha
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hprod : (Rs.map fun a ↦ ‖ζ - rootZeta a‖).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, ha, by rw [h0, norm_zero]⟩)
    have := hsep ζ hζ
    rw [hprod] at this
    exact absurd this (not_le.mpr (pow_pos hh _))
  have hRle : ∀ a ∈ Rs, ‖ζ - rootZeta a‖ ≤ 4 * α₂ := by
    intro a ha
    obtain ⟨-, hang, hdr⟩ := hRmem a ha
    have := norm_rootZeta_le a
    calc ‖ζ - rootZeta a‖ ≤ ‖ζ‖ + ‖rootZeta a‖ := norm_sub_le _ _
      _ ≤ 4 * α₂ := by linarith
  have hNaRs : ∀ a ∈ Na, a ∈ Rs := fun a ha ↦ by
    obtain ⟨h1, h2, h3⟩ := hNa a ha
    exact Multiset.mem_filter.mpr ⟨h1, h2, by linarith⟩
  have hc : (1 : ℝ) ≤ 8 * σ / τ := by rw [le_div_iff₀ hτ]; linarith
  refine ratio_le F hn (p := fun a ↦ rootAngle a < α₂ ∧ rootDrift a ≤ 2 * α₂)
    (g := fun a ↦ 5 * α₂ / ‖ζ - rootZeta a‖) (Rs := Rs) hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- hsub
    rw [F.lam_spec, Multiset.filter_filter, Multiset.le_iff_count]
    intro a
    have h1 := Multiset.le_iff_count.mp hNaR a
    rw [Multiset.count_add]
    simp only [hRs, sepRoots, Multiset.count_filter] at h1 ⊢
    by_cases hq : rootDrift a ≤ η
    · rw [ite_eq_left hq] at h1
      by_cases hp : rootAngle a < α₂ ∧ rootDrift a ≤ 2 * α₂
      · rw [ite_eq_left hp, ite_eq_right (fun h ↦ by linarith [h.2])]; omega
      · have : Multiset.count a Na = 0 := by
          by_contra h0
          exact hp ⟨(hNa a (Multiset.count_ne_zero.mp h0)).2.1, by
            linarith [(hNa a (Multiset.count_ne_zero.mp h0)).2.2]⟩
        rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp h.1)]; omega
    · rw [ite_eq_right hq] at h1
      by_cases hp : rootAngle a < α₂ ∧ rootDrift a ≤ 2 * α₂
      · rw [ite_eq_left hp, ite_eq_left ⟨hp, by linarith [not_le.mp hq]⟩]; omega
      · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp h.1)]; omega
  · intro a ha
    rw [le_div_iff₀ (hRpos a ha)]; linarith [hRle a ha]
  · rw [Multiset.prod_map_div, Multiset.map_const', Multiset.prod_replicate, div_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) (pow_pos hh _) (hsep ζ hζ)
  · intro a ha he
    have hpos := hRpos a (hNaRs a ha)
    obtain ⟨har, hang, hdr⟩ := hNa a ha
    have ha8 : ‖rootZeta a‖ ≤ 1 / 8 := by linarith [norm_rootZeta_le a]
    have e : coordMap n (rootZeta a) = xCoord n a := by
      rw [coordMap, neg_exp_rootZeta (hroot0 a har)]
    rw [← e] at he
    rw [coordMap_inj hn hz8 ha8 he, sub_self, norm_zero] at hpos
    exact lt_irrefl _ hpos
  · intro a ha
    have hpos := hRpos a (hNaRs a ha)
    obtain ⟨har, hang, hdr⟩ := hNa a ha
    have hza := norm_rootZeta_le a
    have ha5 : ‖rootZeta a‖ ≤ 1 / 5 := by linarith
    have e : coordMap n (rootZeta a) = xCoord n a := by
      rw [coordMap, neg_exp_rootZeta (hroot0 a har)]
    rw [← e]
    have hlow := norm_coordMap_sub_ge (n := n) (by linarith : ‖ζ‖ ≤ 1 / 5) ha5
    have hxa := norm_coordMap_le (n := n) ha5
    have hnum : ‖x - coordMap n (rootZeta a)‖ ≤ 1.87 * n * α₂ := by
      have := norm_sub_le x (coordMap n (rootZeta a))
      have h2 : 0.52 * n * ‖rootZeta a‖ ≤ 0.52 * n * (α₂ + α₂ / 64) := by
        have : ‖rootZeta a‖ ≤ α₂ + α₂ / 64 := by linarith
        nlinarith
      have h3 : 4 / 3 * n * α ≤ 4 / 3 * n * α₂ := by nlinarith
      nlinarith
    calc ‖x - coordMap n (rootZeta a)‖ ≤ 1.87 * n * α₂ := hnum
      _ ≤ 5 * α₂ / ‖ζ - rootZeta a‖ * (0.48 * n * ‖ζ - rootZeta a‖) := by
          have e : 5 * α₂ / ‖ζ - rootZeta a‖ * (0.48 * n * ‖ζ - rootZeta a‖) =
              2.4 * n * α₂ := by field_simp; ring
          rw [e]
          have : (0 : ℝ) ≤ n * α₂ := by have : 0 < α₂ := by linarith
                                        positivity
          nlinarith
      _ ≤ 5 * α₂ / ‖ζ - rootZeta a‖ * ‖coordMap n ζ - coordMap n (rootZeta a)‖ := by
          gcongr
          · have : 0 < α₂ := by linarith
            positivity
  · intro i he
    have := congrArg (lamCoord n) he
    rw [coordMap, lamCoord_xCoord hn h1ζ, lamCoord_xCoord hn (F.lam_ne_one i)] at this
    have hd := F.drift_lam i
    rw [← this, rootDrift, norm_neg, Complex.norm_exp, Real.log_exp] at hd
    linarith
  · intro i hp
    obtain ⟨hδ, hb⟩ := removed_bound F hn hθ0 (by linarith) (by linarith) hσ1 hre him hnorm
      (by rw [hx]; field_simp; linarith) i
    have hlr : F.lam i ∈ Rs := Multiset.mem_filter.mpr ⟨Multiset.mem_of_mem_filter
      (F.lam_mem i), hp⟩
    have hδ4 := hRle _ hlr
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    set δ := ‖ζ - rootZeta (F.lam i)‖
    rw [show 8 * σ / τ * (5 * α₂ / δ) = 40 * σ * α₂ / (τ * δ) by field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    have h1 : 30 * (1 + σ / δ) * δ = 30 * δ + 30 * σ := by field_simp
    have : 30 * (1 + σ / δ) * (τ * δ) = τ * (30 * δ + 30 * σ) := by rw [← h1]; ring
    rw [this]
    nlinarith
  · intro i hp
    obtain ⟨hδ, hb⟩ := removed_bound F hn hθ0 (by linarith) (by linarith) hσ1 hre him hnorm
      (by rw [hx]; field_simp; linarith) i
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    set ζ' := rootZeta (F.lam i) with hζ'
    set δ := ‖ζ - ζ'‖ with hδdef
    have hδ8 : 8 * τ ≤ δ := by
      rcases not_and_or.mp hp with h | h
      · rw [not_lt, rootAngle_eq] at h
        have := Complex.abs_im_le_norm (ζ - ζ')
        rw [Complex.sub_im] at this
        have := abs_sub_abs_le_abs_sub ζ'.im ζ.im
        rw [abs_sub_comm] at this
        change α₂ ≤ |ζ'.im| at h
        linarith
      · rw [not_le, rootDrift_eq] at h
        have := Complex.abs_re_le_norm (ζ - ζ')
        rw [Complex.sub_re] at this
        have := abs_sub_abs_le_abs_sub ζ'.re ζ.re
        rw [abs_sub_comm] at this
        change 2 * α₂ < |ζ'.re| at h
        linarith
    have h1 : σ / δ ≤ σ / (8 * τ) := div_le_div_of_nonneg_left (by linarith) (by positivity) hδ8
    have h2 : 30 * (1 + σ / (8 * τ)) ≤ 8 * σ / τ := by
      rw [show 30 * (1 + σ / (8 * τ)) = 30 + 3.75 * (σ / τ) by field_simp; ring]
      have : 8 ≤ σ / τ := by rw [le_div_iff₀ hτ]; linarith
      rw [mul_div_assoc]; linarith
    linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.contour_ratio__sol := @SymBoolFunc.contour_ratio__sol
