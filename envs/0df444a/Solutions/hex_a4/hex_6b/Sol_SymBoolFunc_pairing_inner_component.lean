-- Prove2me | solution 1 for SymBoolFunc.pairing_inner_component
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:51:02.303904+00:00
-- url     : https://prove2.me/submissions/fd2d0837-b547-44b2-9d5d-6bd93bcd02fe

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
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

namespace SymBoolFunc

open Polynomial Finset

theorem coeff_testGF (n : ℕ) (f : ℂ[X]) (k : ℕ) :
    (testGF n f).coeff k =
      if k ≤ n then (-1 : ℂ) ^ k * (n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k) else 0 := by
  rw [testGF, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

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

/-- A monic complex polynomial is the product of `(X - a)^{m_a}` over its distinct roots. -/
theorem monic_eq_prod_roots_pow {P : ℂ[X]} (hP : P.Monic) :
    P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  classical
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_congr rfl
  intro a _
  rw [count_roots]

theorem rootPart_eq_filter {P : ℂ[X]} (hP : P ≠ 0) (Z : Finset ℂ) :
    rootPart P Z =
      ∏ a ∈ P.roots.toFinset.filter (· ∈ Z), (X - C a) ^ P.rootMultiplicity a := by
  classical
  rw [rootPart]
  symm
  apply Finset.prod_subset
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a haZ ha
    have hnot : ¬ P.IsRoot a := by
      intro hr; apply ha
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr), haZ⟩
    rw [rootMultiplicity_eq_zero hnot, pow_zero]

theorem monic_eq_rootPart_mul_rootCompl {P : ℂ[X]} (hP : P.Monic) (Z : Finset ℂ) :
    P = rootPart P Z * rootCompl P Z := by
  classical
  rw [rootPart_eq_filter hP.ne_zero, rootCompl, Finset.sdiff_eq_filter,
    Finset.prod_filter_mul_prod_filter_not]
  exact monic_eq_prod_roots_pow hP

theorem monic_rootPart (P : ℂ[X]) (Z : Finset ℂ) : (rootPart P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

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

theorem isCoprime_X_sub_C_pow_of_eval_ne {a : ℂ} {Q : ℂ[X]} (h : Q.eval a ≠ 0) (m : ℕ) :
    IsCoprime ((X - C a) ^ m) Q :=
  IsCoprime.pow_left ((Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C a)).mpr
    (fun hd ↦ h (dvd_iff_isRoot.mp hd)))

theorem isCoprime_rootPart_of_eval_ne {P Q : ℂ[X]} {Z : Finset ℂ}
    (h : ∀ a ∈ Z, Q.eval a ≠ 0) : IsCoprime (rootPart P Z) Q :=
  IsCoprime.prod_left fun a ha ↦ isCoprime_X_sub_C_pow_of_eval_ne (h a ha) _

theorem aeval_sequenceShift_eq_range (P : ℂ[X]) {K : ℕ} (hP : P.natDegree ≤ K) (y : ℤ → ℂ)
    (k : ℤ) : aeval sequenceShift P y k = ∑ i ∈ range (K + 1), P.coeff i * y (k + i) := by
  rw [aeval_sequenceShift_apply, sum_over_range' P (fun _ ↦ mul_zero _) (K + 1) (by omega)]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

theorem natDegree_testGF_le (n : ℕ) (f : ℂ[X]) : (testGF n f).natDegree ≤ n := by
  rw [testGF]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))

theorem testPairing_eq_aeval (n : ℕ) (f : ℂ[X]) (a : ℤ → ℂ) :
    testPairing n f a = aeval sequenceShift (testGF n f) a 0 := by
  rw [aeval_sequenceShift_eq_range _ (natDegree_testGF_le n f), testPairing]
  apply sum_congr rfl; intro k hk
  have : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [coeff_testGF, this, ↓reduceIte, zero_add]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

include F in
theorem sigma_pos : 0 < W.sigma := by linarith [F.eta_pos, F.eta_le]

end FilterData
namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mem_retained {a : ℂ} : a ∈ F.retained ↔ a ∈ C.Pc.roots ∧ rootDrift a ≤ η := by
  simp [FilterData.retained]

theorem retained_eval_Df_ne {a : ℂ} (ha : a ∈ F.retained) : F.Df.eval a ≠ 0 := by
  obtain ⟨ha1, ha2⟩ := F.mem_retained.mp ha
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha1
    exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp ha1)
  have hna : ‖a‖ ≤ Real.exp η := by
    have h1 : Real.log ‖a‖ ≤ η := (le_abs_self _).trans ha2
    calc ‖a‖ = Real.exp (Real.log ‖a‖) := (Real.exp_log (norm_pos_iff.mpr ha0)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h1
  rw [FilterData.Df, filterPoly, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  intro h
  have h1 : (F.mu i)⁻¹ * a = 1 := by linear_combination -h
  have hτ : η < F.tau i := by
    have := F.eta_le; have := F.sigma_pos
    have h2 := (le_max_right _ _).trans (F.tau_lower i)
    linarith
  have h2 : ‖(F.mu i)⁻¹ * a‖ < 1 := by
    rw [norm_mul, FilterData.mu, norm_inv, norm_neg, Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
    exact lt_of_le_of_lt hna (Real.exp_lt_exp.mpr hτ)
  rw [h1, norm_one] at h2; exact lt_irrefl _ h2

theorem isCoprime_Pret_Df : IsCoprime F.Pret F.Df :=
  isCoprime_rootPart_of_eval_ne fun _ ha ↦ F.retained_eval_Df_ne ha

theorem hermite_spec : F.Pret ∣ F.Df * F.hermite - F.Cf := by
  apply Classical.epsilon_spec (p := fun R : ℂ[X] ↦ F.Pret ∣ F.Df * R - F.Cf)
  obtain ⟨u, w, h⟩ := F.isCoprime_Pret_Df
  exact ⟨w * F.Cf, ⟨-u * F.Cf, by linear_combination F.Cf * h⟩⟩

end FilterData

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

theorem rootMultiplicity_rootPart {P : ℂ[X]} {Z : Finset ℂ} {a : ℂ} (ha : a ∈ Z) :
    (rootPart P Z).rootMultiplicity a = P.rootMultiplicity a := by
  classical
  rw [rootPart, ← count_roots, roots_prod _ _ (prod_ne_zero_iff.mpr fun b _ ↦
    pow_ne_zero _ (X_sub_C_ne_zero b))]
  simp only [roots_pow, roots_X_sub_C]
  rw [Multiset.count_bind, ← Finset.sum_eq_multiset_sum,
    sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb])
      (fun h ↦ (h ha).elim)]
  simp [Multiset.count_nsmul]

/-- A component is a polynomial in the shift applied to the sequence, with a polynomial that
is `1` modulo the factors of the roots in `Z` and divisible by the other factors. -/
theorem seqComponent_eq_aeval (P : ℂ[X]) (Z : Finset ℂ) (y : ℤ → ℂ) :
    ∃ B : ℂ[X], seqComponent P Z y = aeval sequenceShift B y ∧ rootCompl P Z ∣ B ∧
      rootPart P Z ∣ B - 1 := by
  set h := isCoprime_rootPart_rootCompl P Z
  set a := Classical.choose h
  set b := Classical.choose (Classical.choose_spec h)
  have hab : a * rootPart P Z + b * rootCompl P Z = 1 :=
    Classical.choose_spec (Classical.choose_spec h)
  refine ⟨b * rootCompl P Z, rfl, dvd_mul_left _ _, ⟨-a, ?_⟩⟩
  linear_combination hab

theorem pow_dvd_rootPart {P : ℂ[X]} {Z : Finset ℂ} {a : ℂ} (ha : a ∈ Z) :
    (X - C a) ^ P.rootMultiplicity a ∣ rootPart P Z :=
  dvd_prod_of_mem _ ha

theorem pow_dvd_rootCompl {P : ℂ[X]} {Z : Finset ℂ} {a : ℂ} (ha : a ∈ P.roots.toFinset)
    (haZ : a ∉ Z) : (X - C a) ^ P.rootMultiplicity a ∣ rootCompl P Z :=
  dvd_prod_of_mem _ (mem_sdiff.mpr ⟨ha, haZ⟩)

theorem aeval_shift_pow_apply (N : ℕ) (w : ℤ → ℂ) (k : ℤ) :
    (aeval sequenceShift (X ^ N : ℂ[X])) w k = w (k + N) := by
  rw [aeval_sequenceShift_apply]
  simp [Polynomial.sum_monomial_index, X_pow_eq_monomial]

theorem monic_eq_prod_rootFactors {P : ℂ[X]} (hP : P.Monic) :
    P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  have h := monic_eq_rootPart_mul_rootCompl hP P.roots.toFinset
  rw [rootCompl, sdiff_self, bot_eq_empty, prod_empty, mul_one, rootPart] at h
  exact h

/-- To prove `P ∣ Δ` for a split monic `P`, check each primary factor. -/
theorem dvd_of_forall_rootFactor {P Δ : ℂ[X]} (hP : P.Monic)
    (h : ∀ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a ∣ Δ) : P ∣ Δ := by
  rw [monic_eq_prod_rootFactors hP]
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) h
  exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

/-- Step 2 of Lemma `lem:root-count`: if `S_f 𝒞 ≡ ν^N 𝒟` to full multiplicity at the roots of
`Z_in` and `S_f` vanishes to full multiplicity at the other roots of `Z_α`, then the pairing of
`f` with the component of `v` on `Z_α` is the value at `N` of the component of `y` on `Z_in`. -/
theorem pairing_inner_component__sol (F : FilterData C W η) {f : ℂ[X]} {N : ℕ} {Zin Zα : Finset ℂ}
    (hZin : Zin ⊆ Zα) (hZα : Zα ⊆ F.retained)
    (h1 : ∀ a ∈ Zin, (X - Polynomial.C a) ^ C.Pc.rootMultiplicity a ∣
      testGF n f * F.Cf - X ^ N * F.Df)
    (h2 : ∀ a ∈ Zα, a ∉ Zin → (X - Polynomial.C a) ^ C.Pc.rootMultiplicity a ∣ testGF n f) :
    testPairing n f (seqComponent F.Pret Zα F.v) = seqComponent C.Pc Zin C.yc N := by
  obtain ⟨B₁, hB₁, hB₁c, hB₁p⟩ := seqComponent_eq_aeval C.Pc F.retained C.yc
  obtain ⟨B₂, hB₂, hB₂c, hB₂p⟩ := seqComponent_eq_aeval F.Pret Zα F.v
  obtain ⟨B₃, hB₃, hB₃c, hB₃p⟩ := seqComponent_eq_aeval C.Pc Zin C.yc
  set T := testGF n f with hT
  set Δ : ℂ[X] := T * B₂ * F.hermite * B₁ - X ^ N * B₃ with hΔ
  have hmult : ∀ a ∈ F.retained, F.Pret.rootMultiplicity a = C.Pc.rootMultiplicity a :=
    fun a ha ↦ rootMultiplicity_rootPart ha
  have hdvd : C.Pc ∣ Δ := by
    refine dvd_of_forall_rootFactor C.Pc_monic fun a ha ↦ ?_
    set m := C.Pc.rootMultiplicity a
    by_cases hret : a ∈ F.retained
    · have hPret : a ∈ F.Pret.roots.toFinset := by
        rw [Multiset.mem_toFinset]
        change a ∈ (rootPart C.Pc F.retained).roots
        rw [mem_roots (monic_rootPart _ _).ne_zero, ← dvd_iff_isRoot]
        have h := pow_dvd_rootPart (P := C.Pc) hret
        have hm : 1 ≤ m := by
          have := Multiset.mem_toFinset.mp ha
          change 1 ≤ C.Pc.rootMultiplicity a
          rw [← count_roots]; exact Multiset.one_le_count_iff_mem.mpr this
        exact (dvd_pow_self _ (by omega)).trans h
      by_cases hα : a ∈ Zα
      · by_cases hin : a ∈ Zin
        · -- the inner roots
          have e1 : (X - Polynomial.C a) ^ m ∣ B₁ - 1 := (pow_dvd_rootPart hret).trans hB₁p
          have e2 : (X - Polynomial.C a) ^ m ∣ B₂ - 1 := by
            have h := (pow_dvd_rootPart (P := F.Pret) hα).trans hB₂p
            rwa [hmult a hret] at h
          have e3 : (X - Polynomial.C a) ^ m ∣ B₃ - 1 := (pow_dvd_rootPart hin).trans hB₃p
          have e4 : (X - Polynomial.C a) ^ m ∣ F.Df * F.hermite - F.Cf :=
            (pow_dvd_rootPart hret).trans F.hermite_spec
          have e5 : (X - Polynomial.C a) ^ m ∣ F.Df * (T * F.hermite - X ^ N) := by
            have : F.Df * (T * F.hermite - X ^ N) =
                T * (F.Df * F.hermite - F.Cf) + (T * F.Cf - X ^ N * F.Df) := by ring
            rw [this]; exact dvd_add (dvd_mul_of_dvd_right e4 _) (h1 a hin)
          have e6 : (X - Polynomial.C a) ^ m ∣ T * F.hermite - X ^ N :=
            (isCoprime_X_sub_C_pow_of_eval_ne (F.retained_eval_Df_ne hret) m).dvd_of_dvd_mul_left
              e5
          have e7 : Δ = (T * F.hermite - X ^ N) + T * F.hermite * (B₂ * (B₁ - 1) + (B₂ - 1)) -
              X ^ N * (B₃ - 1) := by rw [hΔ]; ring
          rw [e7]
          exact dvd_sub (dvd_add e6 (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right e1 _)
            e2) _)) (dvd_mul_of_dvd_right e3 _)
        · -- the outer roots
          have e1 := h2 a hα hin
          have e2 : (X - Polynomial.C a) ^ m ∣ B₃ := (pow_dvd_rootCompl ha hin).trans hB₃c
          exact dvd_sub (by rw [mul_assoc, mul_assoc]; exact dvd_mul_of_dvd_left e1 _)
            (dvd_mul_of_dvd_right e2 _)
      · -- the retained roots of angle at least `α`
        have e1 : (X - Polynomial.C a) ^ m ∣ B₂ := by
          have h := (pow_dvd_rootCompl hPret hα).trans hB₂c
          rwa [hmult a hret] at h
        have e2 : (X - Polynomial.C a) ^ m ∣ B₃ :=
          (pow_dvd_rootCompl ha fun h ↦ hα (hZin h)).trans hB₃c
        exact dvd_sub (by
          rw [show T * B₂ * F.hermite * B₁ = B₂ * (T * F.hermite * B₁) by ring]
          exact dvd_mul_of_dvd_left e1 _) (dvd_mul_of_dvd_right e2 _)
    · -- the removed roots
      have e1 : (X - Polynomial.C a) ^ m ∣ B₁ := (pow_dvd_rootCompl ha hret).trans hB₁c
      have e2 : (X - Polynomial.C a) ^ m ∣ B₃ :=
        (pow_dvd_rootCompl ha fun h ↦ hret (hZα (hZin h))).trans hB₃c
      exact dvd_sub (dvd_mul_of_dvd_right e1 _) (dvd_mul_of_dvd_right e2 _)
  have hzero : aeval sequenceShift Δ C.yc = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd
    rw [hQ, mul_comm, map_mul, Module.End.mul_apply,
      twoSidedPolynomialRecurrence_iff_aeval.mp C.minimal_complex.2.1, map_zero]
  have hL : testPairing n f (seqComponent F.Pret Zα F.v) =
      aeval sequenceShift (T * B₂ * F.hermite * B₁) C.yc 0 := by
    rw [testPairing_eq_aeval, hB₂, FilterData.v, FilterData.yret, hB₁]
    simp only [map_mul, Module.End.mul_apply]
    rfl
  have hR : seqComponent C.Pc Zin C.yc N = aeval sequenceShift (X ^ N * B₃) C.yc 0 := by
    rw [hB₃, map_mul, Module.End.mul_apply, aeval_shift_pow_apply, zero_add]
  rw [hL, hR]
  have := congrFun hzero 0
  rw [hΔ, map_sub, LinearMap.sub_apply, Pi.sub_apply] at this
  simpa [sub_eq_zero] using this

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.pairing_inner_component__sol := @SymBoolFunc.pairing_inner_component__sol
