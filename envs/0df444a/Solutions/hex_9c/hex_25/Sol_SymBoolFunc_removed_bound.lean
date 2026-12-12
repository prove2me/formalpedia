-- Prove2me | solution 1 for SymBoolFunc.removed_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:59.560814+00:00
-- url     : https://prove2.me/submissions/ddc03c3e-1190-4cfc-b2d2-389060353e32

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
import Theorems.hex_02.hex_91.Thm_SymBoolFunc_norm_one_sub_exp_ge
import Theorems.hex_b9.hex_17.Thm_SymBoolFunc_removed_factor_le
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

namespace SymBoolFunc

open Complex
open scoped Real

theorem neg_exp_rootZeta {lam : ℂ} (h : lam ≠ 0) : -Complex.exp (rootZeta lam) = lam := by
  rw [rootZeta, Complex.exp_log (neg_ne_zero.mpr h), neg_neg]

theorem rootDrift_eq (lam : ℂ) : rootDrift lam = |(rootZeta lam).re| := by
  rw [rootDrift, rootZeta, Complex.log_re, norm_neg]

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

include F in
theorem sigma_pos : 0 < W.sigma := by linarith [F.eta_pos, F.eta_le]

theorem tau_pos (i : Fin F.K) : 0 < F.tau i :=
  lt_of_lt_of_le F.sigma_pos ((le_max_right _ _).trans (F.tau_lower i))

theorem norm_mu_inv_lt (i : Fin F.K) : ‖(F.mu i)⁻¹‖ < 1 := by
  rw [FilterData.mu, norm_inv, norm_neg, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (F.tau_pos i))

end FilterData

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mu_ne_one (i : Fin F.K) : F.mu i ≠ 1 := by
  intro h
  have h1 : ‖F.mu i‖ = 1 := by rw [h, norm_one]
  have h2 : ‖(F.mu i)⁻¹‖ < 1 := F.norm_mu_inv_lt i
  rw [norm_inv, h1, inv_one] at h2; exact lt_irrefl _ h2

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

open Complex

open scoped Real

theorem moved_factor_eq {n : ℕ} (hn : 0 < n) {z' x : ℂ} (h1 : -Complex.exp z' ≠ 1) :
    (x - xCoord n (-Complex.exp z')) / (n - xCoord n (-Complex.exp z')) =
      (1 - Complex.exp (-z')) / 2 + x / (2 * n) * (1 + Complex.exp (-z')) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : Complex.exp z' ≠ 0 := Complex.exp_ne_zero _
  have h2 : (1 : ℂ) + Complex.exp z' ≠ 0 := by
    intro h; apply h1; linear_combination -h
  have hden : (n : ℂ) - xCoord n (-Complex.exp z') = 2 * n * Complex.exp z' / (1 + Complex.exp z')
    := by unfold xCoord; field_simp; ring
  rw [hden, Complex.exp_neg]
  unfold xCoord
  field_simp
  ring

theorem coord_factor_eq {n : ℕ} (hn : 0 < n) {ζ ζ' : ℂ} (h1 : -Complex.exp ζ ≠ 1)
    (h2 : -Complex.exp ζ' ≠ 1) :
    (xCoord n (-Complex.exp ζ) - xCoord n (-Complex.exp ζ')) /
        (n - xCoord n (-Complex.exp ζ')) =
      (1 - Complex.exp (ζ - ζ')) / (1 + Complex.exp ζ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : Complex.exp ζ' ≠ 0 := Complex.exp_ne_zero _
  have h3 : (1 : ℂ) + Complex.exp ζ ≠ 0 := by intro h; apply h1; linear_combination -h
  have h4 : (1 : ℂ) + Complex.exp ζ' ≠ 0 := by intro h; apply h2; linear_combination -h
  rw [Complex.exp_sub]
  unfold xCoord
  field_simp
  ring

theorem exp_ne_neg_one_of_small {ζ : ℂ} (h : ‖ζ‖ < 1 / 2) : -Complex.exp ζ ≠ 1 := by
  intro h1
  have h2 : Complex.exp ζ = -1 := by linear_combination -h1
  have h3 := Complex.norm_exp_sub_one_le (x := ζ) (by linarith)
  rw [h2] at h3
  norm_num at h3
  linarith

theorem one_add_exp_ne_zero_of_small {ζ : ℂ} (h : ‖ζ‖ < 1 / 2) : 1 + Complex.exp ζ ≠ 0 := by
  intro h1; apply exp_ne_neg_one_of_small h; linear_combination -h1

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

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

/-- The factor of one removed root and its moved pole, `eq:removed-factor`, in the form used by
`ratio_le`. -/
theorem removed_bound__sol (F : FilterData C W η) (hn : 0 < n) {θ : ℝ} (hθ0 : 0 < θ)
    (hηθ : η + θ ≤ 1 / 16) (h4 : 4 * η + θ ≤ W.sigma) (hσ1 : W.sigma ≤ 1) {ζ x : ℂ}
    (hre : |ζ.re| ≤ η) (him : |ζ.im| ≤ θ) (hnorm : ‖ζ‖ ≤ η + θ)
    (hx : ‖x‖ / (2 * n) ≤ W.sigma) (i : Fin F.K) :
    0 < ‖ζ - rootZeta (F.lam i)‖ ∧
    ‖(x - xCoord n (F.mu i)) / (n - xCoord n (F.mu i))‖ ≤
      30 * (1 + W.sigma / ‖ζ - rootZeta (F.lam i)‖) *
        ‖(coordMap n ζ - xCoord n (F.lam i)) / (n - xCoord n (F.lam i))‖ := by
  have hη0 := F.eta_pos
  set ζ' := rootZeta (F.lam i) with hζ'
  set σ := W.sigma with hσ
  have hσ0 : 0 < σ := F.sigma_pos
  set z' : ℂ := (F.tau i : ℂ) + (ζ'.im : ℂ) * Complex.I with hz'
  have hmu : F.mu i = -Complex.exp z' := rfl
  have hlam : F.lam i = -Complex.exp ζ' := (neg_exp_rootZeta (F.lam_ne_zero i)).symm
  have hdrift := F.drift_lam i
  rw [rootDrift_eq] at hdrift
  change η < |ζ'.re| at hdrift
  have hδ : 0 < ‖ζ - ζ'‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    rw [sub_eq_zero] at h0
    have : |ζ.re| = |ζ'.re| := by rw [h0]
    linarith
  refine ⟨hδ, ?_⟩
  set δ := ‖ζ - ζ'‖ with hδdef
  have hz8 : ‖ζ‖ ≤ 1 / 8 := by linarith
  have h1ζ : -Complex.exp ζ ≠ 1 := exp_ne_neg_one_of_small (by linarith)
  have hmov := moved_factor_eq hn (x := x) (hmu ▸ F.mu_ne_one i)
  have hcrd := coord_factor_eq hn h1ζ (hlam ▸ F.lam_ne_one i)
  rw [hmu, hmov]
  rw [hlam, coordMap, hcrd]
  have hexp := norm_one_add_exp_bounds hz8
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiff_re : |ζ'.re| - |ζ.re| ≤ δ := by
    have := Complex.abs_re_le_norm (ζ - ζ')
    rw [Complex.sub_re] at this
    have := abs_sub_abs_le_abs_sub ζ'.re ζ.re
    rw [abs_sub_comm] at this
    linarith
  have hdiff_im : |ζ'.im| - |ζ.im| ≤ δ := by
    have := Complex.abs_im_le_norm (ζ - ζ')
    rw [Complex.sub_im] at this
    have := abs_sub_abs_le_abs_sub ζ'.im ζ.im
    rw [abs_sub_comm] at this
    linarith
  have hτ0 := F.tau_pos i
  have hτi : F.tau i ≤ 2 * (2 * |ζ'.re| + σ) := by
    have h0 := F.tau_upper i
    have hd0 : 0 ≤ rootDrift (F.lam i) := abs_nonneg _
    have hs0 := F.sigma_pos
    have h2 : max (2 * rootDrift (F.lam i)) W.sigma ≤ 2 * rootDrift (F.lam i) + W.sigma :=
      max_le (by linarith) (by linarith)
    have h3 : rootDrift (F.lam i) = |ζ'.re| := rootDrift_eq _
    rw [h3] at h2 h0
    linarith
  have hz'n : ‖z'‖ ≤ 5 * δ + 3 * σ := by
    have h1 := Complex.norm_le_abs_re_add_abs_im z'
    have e1 : z'.re = F.tau i := by simp [hz']
    have e2 : z'.im = ζ'.im := by simp [hz']
    rw [e1, e2, abs_of_pos hτ0] at h1
    linarith
  have hπ := Real.pi_lt_d2
  have harg : |ζ'.im| ≤ π := by
    rw [hζ', rootZeta, Complex.log_im]; exact Complex.abs_arg_le_pi _
  have him' : |(ζ - ζ').im| ≤ 3.3 := by
    rw [Complex.sub_im]
    have := abs_sub ζ.im ζ'.im
    linarith
  have hrf := removed_factor_le (n := (n : ℝ)) (s := σ) (x := x) hn0 (by rw [hz']; simp; linarith)
    hσ0.le hσ1 hx hexp.2 (by linarith [hexp.1]) him' hδ hz'n
  rw [Complex.ofReal_natCast] at hrf
  have hden : 0 < ‖(1 - Complex.exp (ζ - ζ')) / (1 + Complex.exp ζ)‖ := by
    refine norm_pos_iff.mpr (div_ne_zero ?_ (one_add_exp_ne_zero_of_small (by linarith)))
    have := norm_one_sub_exp_ge him'
    intro h0
    rw [h0, norm_zero] at this
    have : 0 < min 1 δ := lt_min one_pos hδ
    linarith
  rwa [div_le_iff₀ hden] at hrf

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.removed_bound__sol := @SymBoolFunc.removed_bound__sol
