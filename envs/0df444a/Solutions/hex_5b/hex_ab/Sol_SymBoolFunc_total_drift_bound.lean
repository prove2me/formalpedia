-- Prove2me | solution 1 for SymBoolFunc.total_drift_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:51.369312+00:00
-- url     : https://prove2.me/submissions/8a774894-6fb2-43c8-99a2-ea6885fa48bd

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
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Theorems.hex_31.hex_de.Thm_SymBoolFunc_bounded_block_arithmetic
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

theorem Real.abs_log_eq_posLog_add_posLog_inv (x : ℝ) : |Real.log x| = Real.posLog x + Real.posLog x⁻¹ := by
  rw [Real.posLog_apply, Real.posLog_apply, Real.log_inv]
  rcases le_total 0 (Real.log x) with h | h
  · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (neg_nonpos.mpr h), add_zero]
  · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_add]

end

section

namespace SymBoolFunc

open Polynomial Matrix

variable {K : Type*} [Field K]

theorem recurrenceValue_eq_sum {d : ℕ} (x : ℕ → K) (P : K[X]) (k : ℕ)
    (hP : P.degree < d) : recurrenceValue x P k = ∑ j : Fin d, x (k + j.val) * P.coeff j.val :=
  (Polynomial.sum_fin (fun j a ↦ x (k + j) * a) (fun _ ↦ mul_zero _) hP).symm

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

/-- A monic polynomial satisfied by `y` is its minimal polynomial if some Hankel matrix of
size `deg P` is nonsingular. -/
theorem isMinimalPolynomial_of_twoSidedHankel {y : ℤ → K} {P : K[X]} (hP : P.Monic)
    (hy : TwoSidedPolynomialRecurrence y P) (k : ℤ)
    (hdet : (twoSidedHankel y k P.natDegree).det ≠ 0) : IsMinimalPolynomial y P := by
  refine ⟨hP, hy, fun Q hQ ↦ ?_⟩
  have hRrec : TwoSidedPolynomialRecurrence y (Q %ₘ P) := by
    have hsplit := modByMonic_add_div Q P
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ ⊢
    have hP' := twoSidedPolynomialRecurrence_iff_aeval.mp hy
    rw [← hsplit, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply] at hQ
    have hcomm : aeval sequenceShift P (aeval sequenceShift (Q /ₘ P) y) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hP',
        map_zero]
    rw [hcomm, add_zero] at hQ
    exact hQ
  have hR0 := eq_zero_of_twoSidedHankel_det_ne_zero hdet hRrec
    ((degree_modByMonic_lt Q hP).trans_le degree_le_natDegree)
  exact (modByMonic_eq_zero_iff_dvd hP).mp hR0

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

open Finset in
/-- The monic reverse `z^d P(1/z)/P(0)`. -/
noncomputable def monicReverse (P : K[X]) : K[X] := C (P.coeff 0)⁻¹ * P.reverse

theorem natDegree_monicReverse {P : K[X]} (h0 : P.coeff 0 ≠ 0) :
    (monicReverse P).natDegree = P.natDegree := by
  rw [monicReverse, natDegree_C_mul (inv_ne_zero h0), reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (Or.inr h0), Nat.sub_zero]

theorem monic_monicReverse {P : K[X]} (h0 : P.coeff 0 ≠ 0) : (monicReverse P).Monic := by
  rw [Monic, monicReverse, leadingCoeff_mul, leadingCoeff_C, reverse_leadingCoeff,
    trailingCoeff_eq_coeff_zero h0, inv_mul_cancel₀ h0]

theorem coeff_monicReverse {P : K[X]} (j : ℕ) (hj : j ≤ P.natDegree) :
    (monicReverse P).coeff j = (P.coeff 0)⁻¹ * P.coeff (P.natDegree - j) := by
  rw [monicReverse, coeff_C_mul, coeff_reverse, revAt_le hj]

open Finset in
theorem TwoSidedPolynomialRecurrence.reflect {y : ℤ → K} {P : K[X]}
    (hy : TwoSidedPolynomialRecurrence y P) (h0 : P.coeff 0 ≠ 0) (b : ℤ) :
    TwoSidedPolynomialRecurrence (fun k ↦ y (b - k)) (monicReverse P) := by
  set d := P.natDegree
  have hdR : (monicReverse P).degree < (d + 1 : ℕ) := by
    rw [degree_lt_iff_coeff_zero]; intro m hm
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_monicReverse h0]; exact_mod_cast hm
  have hd : P.degree < (d + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  intro k
  rw [← Polynomial.sum_fin (fun j a ↦ y (b - (k + j)) * a) (fun _ ↦ mul_zero _) hdR,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ y (b - (k + j)) * (monicReverse P).coeff j)]
  have he := hy (b - k - d)
  rw [← Polynomial.sum_fin (fun j a ↦ y (b - k - d + j) * a) (fun _ ↦ mul_zero _) hd,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ y (b - k - d + j) * P.coeff j)] at he
  rw [← sum_range_reflect] at he
  have : ∑ j ∈ range (d + 1), y (b - (k + j)) * (monicReverse P).coeff j =
      (P.coeff 0)⁻¹ *
        ∑ j ∈ range (d + 1), y (b - k - d + ↑(d + 1 - 1 - j)) * P.coeff (d + 1 - 1 - j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [coeff_monicReverse j hjd, show d + 1 - 1 - j = d - j by omega,
      show b - k - (d : ℤ) + ((d - j : ℕ) : ℤ) = b - (k + j) by push_cast [Nat.cast_sub hjd]; ring]
    ring
  rw [this, he, mul_zero]

theorem IsMinimalPolynomial.reflect {y : ℤ → K} {P : K[X]} (hP : IsMinimalPolynomial y P)
    (b : ℤ) : IsMinimalPolynomial (fun k ↦ y (b - k)) (monicReverse P) := by
  classical
  have h0 := hP.coeff_zero_ne_zero
  set d := P.natDegree with hd
  apply isMinimalPolynomial_of_twoSidedHankel (monic_monicReverse h0) (hP.2.1.reflect h0 b) 0
  rw [natDegree_monicReverse h0]
  by_cases hd0 : d = 0
  · rw [← hd, hd0, Matrix.det_isEmpty]; exact one_ne_zero
  have hH : twoSidedHankel (fun k ↦ y (b - k)) 0 d =
      (twoSidedHankel y (b - 2 * (d - 1 : ℕ)) d).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [twoSidedHankel, Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply,
      Fin.val_rev, zero_add]
    congr 1
    have hi := i.isLt; have hj := j.isLt
    push_cast [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub (show i.val + 1 ≤ d by omega),
      Nat.cast_sub (show j.val + 1 ≤ d by omega)]
    ring
  rw [hH, Matrix.det_submatrix_equiv_self]
  exact twoSidedHankel_det_ne_zero hP (Nat.one_le_iff_ne_zero.mpr hd0) _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem signWord_eq_one_or {n : ℕ} (F : Profile n) {k : ℤ} (h0 : 0 ≤ k) (hn : k ≤ n) :
    signWord F k = 1 ∨ signWord F k = -1 := by
  have hk : 0 ≤ k ∧ k.toNat ≤ n := ⟨h0, by omega⟩
  simp only [signWord, hk, and_self, dite_true]
  cases F ⟨k.toNat, by omega⟩ <;> simp [boolValue]

theorem CentralData.minimal_complex (C : CentralData S) : IsMinimalPolynomial C.yc C.Pc := by
  have := C.minimal.map (algebraMap ℚ ℂ)
  have h1 : C.yc = fun k ↦ algebraMap ℚ ℂ (C.y k) := by
    funext k; simp [CentralData.yc]
  rw [h1]; exact this

theorem reverse_X_sub_C' (a : ℂ) : (X - C a).reverse = 1 - C a * X := by
  ext n
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases n with _ | _ | n
  · rw [revAt_le (by norm_num)]; simp
  · rw [revAt_le (by norm_num)]; simp [coeff_one]
  · rw [revAt_eq_self_of_lt (by omega)]
    simp [coeff_X, coeff_one]

theorem reverse_multiset_prod (s : Multiset ℂ[X]) :
    (s.prod).reverse = (s.map reverse).prod := by
  induction s using Multiset.induction with
  | empty => simp [reverse]
  | cons p s ih => rw [Multiset.prod_cons, reverse_mul_of_domain, ih, Multiset.map_cons,
      Multiset.prod_cons]

theorem monicReverse_eq_prod {P : ℂ[X]} (hP : P.Monic) (h0 : P.coeff 0 ≠ 0) :
    monicReverse P = (P.roots.map fun a ↦ X - C a⁻¹).prod := by
  have hsplit := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree
  have hroot0 : ∀ a ∈ P.roots, a ≠ 0 := by
    intro a ha h; apply h0
    rw [coeff_zero_eq_eval_zero]
    have := (mem_roots hP.ne_zero).mp ha
    rw [h] at this; exact this
  have hrev : P.reverse =
      C ((P.roots.map fun a ↦ -a).prod) * (P.roots.map fun a ↦ X - C a⁻¹).prod := by
    conv_lhs => rw [← hsplit]
    rw [reverse_multiset_prod, Multiset.map_map]
    rw [show (P.roots.map (reverse ∘ fun a ↦ X - C a)) =
        P.roots.map (fun a ↦ C (-a) * (X - C a⁻¹)) from Multiset.map_congr rfl fun a ha ↦ by
          simp only [Function.comp, reverse_X_sub_C']
          rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (hroot0 a ha)]
          simp; ring]
    rw [Multiset.prod_map_mul, map_multiset_prod C, Multiset.map_map]
    rfl
  have hc0 : P.coeff 0 = (P.roots.map fun a ↦ -a).prod := by
    rw [coeff_zero_eq_eval_zero]
    conv_lhs => rw [← hsplit]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro a _; simp
  rw [monicReverse, hrev, ← mul_assoc, ← C_mul, ← hc0, inv_mul_cancel₀ h0, C_1, one_mul]

theorem roots_monicReverse {P : ℂ[X]} (hP : P.Monic) (h0 : P.coeff 0 ≠ 0) :
    (monicReverse P).roots = P.roots.map (·⁻¹) := by
  rw [monicReverse_eq_prod hP h0,
    show (P.roots.map fun a ↦ X - C a⁻¹) = (P.roots.map (·⁻¹)).map fun b ↦ X - C b by
      rw [Multiset.map_map]; rfl]
  exact roots_multiset_prod_X_sub_C _

theorem monicReverse_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (P : K[X]) :
    (monicReverse P).map f = monicReverse (P.map f) := by
  rw [monicReverse, monicReverse, Polynomial.map_mul, map_C, map_inv₀, coeff_map, reverse,
    reverse, natDegree_map_eq_of_injective f.injective, reflect_map]

theorem totalDrift_eq_logMahler {P : ℂ[X]} (hP : P.Monic) (h0 : P.coeff 0 ≠ 0) :
    totalDrift P = Real.log P.mahlerMeasure + Real.log (monicReverse P).mahlerMeasure := by
  rw [← logMahlerMeasure_eq_log_MahlerMeasure, ← logMahlerMeasure_eq_log_MahlerMeasure,
    logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,
    logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, hP.leadingCoeff,
    (monic_monicReverse h0).leadingCoeff, roots_monicReverse hP h0, Multiset.map_map]
  simp only [norm_one, Real.log_one, zero_add, totalDrift, rootDrift]
  rw [← Multiset.sum_map_add]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp only [Function.comp, norm_inv]
  exact Real.abs_log_eq_posLog_add_posLog_inv _

theorem sign_block_arithmetic {y : ℤ → ℚ} {P : ℚ[X]} (hP : IsMinimalPolynomial y P)
    (hd : 1 ≤ P.natDegree) (b : ℤ) {N : ℕ} (hN : 2 * P.natDegree ≤ N)
    (hsign : ∀ k : ℕ, k < N → y (b + k) = 1 ∨ y (b + k) = -1) :
    ((P.natDegree : ℝ) ^ ((P.natDegree : ℝ) / 2) < 2 ^ (N - 2 * P.natDegree + 1) →
      ∃ Q : ℤ[X], Q.Monic ∧ Q.map (Int.castRingHom ℚ) = P) ∧
    Real.log (P.map (algebraMap ℚ ℂ)).mahlerMeasure ≤
      P.natDegree * Real.log P.natDegree / (N - 2 * P.natDegree + 1 : ℕ) := by
  classical
  set d := P.natDegree
  let x : ℕ → ℤ := fun k ↦ if y (b + k) = 1 then 1 else -1
  have hxy : ∀ k, k < N → (x k : ℚ) = y (b + k) := by
    intro k hk
    rcases hsign k hk with h | h
    · simp [x, h]
    · have : y (b + k) ≠ 1 := by rw [h]; norm_num
      simp only [x, this, ite_false]; push_cast; rw [h]
  have hx : ∀ k, k < N → x k = 1 ∨ x k = -1 := by
    intro k _; by_cases h : y (b + k) = 1 <;> simp [x, h]
  have hdeg : P.degree < (d + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  have hrec : PolynomialRecurrenceOn (fun k ↦ (x k : ℚ)) P 0 N := by
    intro k _ hk
    rw [recurrenceValue_eq_sum _ _ _ hdeg]
    have h := hP.2.1 (b + k)
    rw [← Polynomial.sum_fin (fun j a ↦ y (b + k + j) * a) (fun _ ↦ mul_zero _) hdeg] at h
    rw [← h]
    apply sum_congr rfl
    intro j _
    rw [hxy (k + j.val) (by omega)]
    push_cast; ring_nf
  have hdet : (hankel x 0 d).det ≠ 0 := by
    have h1 := twoSidedHankel_det_ne_zero hP hd b
    have hmap : twoSidedHankel y b d = (hankel x 0 d).map (Int.castRingHom ℚ) := by
      ext i j
      simp only [twoSidedHankel, hankel, Matrix.of_apply, Matrix.map_apply, eq_intCast, zero_add]
      rw [hxy (i.val + j.val) (by omega)]; push_cast; ring_nf
    rw [hmap] at h1
    intro h0; apply h1
    have := (Int.castRingHom ℚ).map_det (hankel x 0 d)
    rw [h0, map_zero] at this
    exact this.symm
  exact bounded_block_arithmetic x P hP.1 hd hP.coeff_zero_ne_zero hN hx hrec hdet

theorem totalDrift_nonneg (P : ℂ[X]) : 0 ≤ totalDrift P :=
  Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _

/-- Corollary `cor:total-drift`: under (W), `T (u - 2d) ≤ 2 d log d`. -/
theorem total_drift_bound__sol (C : CentralData S) (W : WorkingBlock C) :
    totalDrift C.Pc * ((W.u : ℝ) - 2 * C.d) ≤ 2 * C.d * Real.log C.d := by
  have hd1 : (1 : ℝ) ≤ C.d := by exact_mod_cast C.degree_pos
  have hdl : 0 ≤ (C.d : ℝ) * Real.log C.d := mul_nonneg (by linarith) (Real.log_nonneg hd1)
  by_cases hu : W.u ≤ 2 * C.d
  · have : (W.u : ℝ) - 2 * C.d ≤ 0 := by have : (W.u : ℝ) ≤ 2 * C.d := by exact_mod_cast hu
                                         linarith
    nlinarith [totalDrift_nonneg C.Pc]
  push Not at hu
  have h2t := W.two_t_lt
  set N := W.u - 1 with hN
  have hNd : 2 * C.P.natDegree ≤ N := by unfold CentralData.d at hu; omega
  have hσ : ((N - 2 * C.P.natDegree + 1 : ℕ) : ℝ) = (W.u : ℝ) - 2 * C.d := by
    unfold CentralData.d; rw [Nat.cast_add, Nat.cast_sub hNd]; push_cast
    rw [hN, Nat.cast_sub (by omega)]; push_cast; ring
  have hσpos : (0 : ℝ) < (W.u : ℝ) - 2 * C.d := by
    have : (2 * C.d + 1 : ℝ) ≤ W.u := by exact_mod_cast hu
    linarith
  -- the forward block
  have hfwd := (sign_block_arithmetic (N := N) C.minimal C.degree_pos (W.t + 1) hNd
    (fun k hk ↦ by
    have h := W.agree (W.t + 1 + k) (by omega) (by unfold WorkingBlock.u at hN; omega)
    have hs := signWord_eq_one_or S.F (k := W.t + 1 + k) (by omega)
      (by unfold WorkingBlock.u at hN; omega)
    simp only [CentralData.yc, Standing.Z] at h
    rcases hs with h' | h' <;> rw [h'] at h <;> push_cast at h
    · left; exact_mod_cast h
    · right; exact_mod_cast h)).2
  -- the reversed block
  have hmin' := C.minimal.reflect ((n : ℤ) - W.t - 1)
  have h0 := C.minimal.coeff_zero_ne_zero
  have hdeg' : (monicReverse C.P).natDegree = C.P.natDegree := natDegree_monicReverse h0
  have hrev := (sign_block_arithmetic (N := N) hmin' (by rw [hdeg']; exact C.degree_pos) 0
    (by rw [hdeg']; exact hNd) (fun k hk ↦ by
      have h := W.agree ((n : ℤ) - W.t - 1 - k) (by unfold WorkingBlock.u at hN; omega) (by omega)
      have hs := signWord_eq_one_or S.F (k := (n : ℤ) - W.t - 1 - k)
        (by unfold WorkingBlock.u at hN; omega) (by omega)
      simp only [CentralData.yc, Standing.Z] at h
      simp only [zero_add]
      rcases hs with h' | h' <;> rw [h'] at h <;> push_cast at h
      · left; exact_mod_cast h
      · right; exact_mod_cast h)).2
  rw [hdeg', monicReverse_map] at hrev
  have hT := totalDrift_eq_logMahler (C.minimal_complex.1)
    (by simp only [CentralData.Pc, coeff_map, ne_eq, map_eq_zero]; exact h0)
  unfold CentralData.d at hσ hσpos ⊢
  rw [hσ] at hfwd hrev
  change Real.log C.Pc.mahlerMeasure ≤ _ at hfwd
  change Real.log (monicReverse C.Pc).mahlerMeasure ≤ _ at hrev
  rw [hT]
  rw [le_div_iff₀ hσpos] at hfwd hrev
  nlinarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.total_drift_bound__sol := @SymBoolFunc.total_drift_bound__sol
