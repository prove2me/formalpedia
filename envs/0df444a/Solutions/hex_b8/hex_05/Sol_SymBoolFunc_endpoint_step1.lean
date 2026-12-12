-- Prove2me | solution 1 for SymBoolFunc.endpoint_step1
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:57.58958+00:00
-- url     : https://prove2.me/submissions/96140c3c-1d4e-4e3f-a22b-926c4d5fa219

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
import Theorems.hex_7b.hex_58.Thm_SymBoolFunc_geomTailPoly_basic
import Theorems.hex_fd.hex_bc.Thm_SymBoolFunc_geometric_tails_local
import Theorems.hex_84.hex_7d.Thm_SymBoolFunc_hasSum_sq_geomTail
import Theorems.hex_7d.hex_e9.Thm_SymBoolFunc_main_term_bound
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

end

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

theorem TwoSidedPolynomialRecurrence.mul_left {P : K[X]} {y : ℤ → K}
    (hy : TwoSidedPolynomialRecurrence y P) (Q : K[X]) :
    TwoSidedPolynomialRecurrence y (Q * P) := by
  rw [twoSidedPolynomialRecurrence_iff_aeval] at hy ⊢
  rw [map_mul, Module.End.mul_apply, hy, map_zero]

theorem TwoSidedPolynomialRecurrence.of_dvd {P Q : K[X]} {y : ℤ → K}
    (hy : TwoSidedPolynomialRecurrence y P) (hPQ : P ∣ Q) :
    TwoSidedPolynomialRecurrence y Q := by
  obtain ⟨A, rfl⟩ := hPQ
  simpa only [mul_comm P A] using hy.mul_left A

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

/-- The defining property of components: the component on `Z` satisfies `rootPart P Z`,
the remainder satisfies `rootCompl P Z`, and these two properties determine it. -/
theorem seqComponent_spec {P : ℂ[X]} (hP : P.Monic) {y : ℤ → ℂ}
    (hy : TwoSidedPolynomialRecurrence y P) (Z : Finset ℂ) :
    TwoSidedPolynomialRecurrence (seqComponent P Z y) (rootPart P Z) ∧
      TwoSidedPolynomialRecurrence (y - seqComponent P Z y) (rootCompl P Z) ∧
      ∀ u : ℤ → ℂ, TwoSidedPolynomialRecurrence u (rootPart P Z) →
        TwoSidedPolynomialRecurrence (y - u) (rootCompl P Z) → u = seqComponent P Z y := by
  have hPZ := monic_eq_rootPart_mul_rootCompl hP Z
  set h := isCoprime_rootPart_rootCompl P Z
  set a := Classical.choose h
  set b := Classical.choose (Classical.choose_spec h)
  have hab : a * rootPart P Z + b * rootCompl P Z = 1 :=
    Classical.choose_spec (Classical.choose_spec h)
  have hy' : aeval sequenceShift P y = 0 := twoSidedPolynomialRecurrence_iff_aeval.mp hy
  have hcomp : seqComponent P Z y = aeval sequenceShift (b * rootCompl P Z) y := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [twoSidedPolynomialRecurrence_iff_aeval, hcomp, ← Module.End.mul_apply, ← map_mul,
      show rootPart P Z * (b * rootCompl P Z) = b * P by rw [mul_left_comm, ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · have hsub : y - seqComponent P Z y = aeval sequenceShift (a * rootPart P Z) y := by
      have : aeval sequenceShift (a * rootPart P Z) y +
          aeval sequenceShift (b * rootCompl P Z) y = y := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [hcomp]; exact (eq_sub_of_add_eq this).symm
    rw [twoSidedPolynomialRecurrence_iff_aeval, hsub, ← Module.End.mul_apply, ← map_mul,
      show rootCompl P Z * (a * rootPart P Z) = a * P by
        rw [mul_left_comm, mul_comm (rootCompl P Z), ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · intro u hu hyu
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hu hyu
    have h1 : u = aeval sequenceShift (b * rootCompl P Z) u := by
      have : aeval sequenceShift (a * rootPart P Z) u +
          aeval sequenceShift (b * rootCompl P Z) u = u := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [map_mul, Module.End.mul_apply, hu, map_zero, zero_add] at this
      exact this.symm
    have h2 : aeval sequenceShift (b * rootCompl P Z) (y - u) = 0 := by
      rw [map_mul, Module.End.mul_apply, hyu, map_zero]
    rw [map_sub, sub_eq_zero] at h2
    rw [hcomp, h1, h2]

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

theorem ShortAnnihilator.dvd_complex {C : CentralData S} (A : ShortAnnihilator C) :
    C.Pc ∣ A.Ac := by
  have := Polynomial.map_dvd (algebraMap ℚ ℂ) A.dvd
  rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
    from RingHom.ext_int _ _] at this

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem CentralData.Pc_eval_zero_ne (C : CentralData S) : C.Pc.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact C.minimal_complex.coeff_zero_ne_zero

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric
open scoped ComplexConjugate

/-- Lemma `lem:geometric-tails`, tail bound: `∑_{j ≥ 1} q^j |ψ_{m,q}(j)| ≤ q^{(m+2)/2}/(1-q)`. -/
theorem geometric_tails_sum (m : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Summable (fun j : ℕ ↦ q ^ (j + 1) * ‖(geomTailPoly m q).eval ((j + 1 : ℕ) : ℂ)‖) ∧
      ∑' j : ℕ, q ^ (j + 1) * ‖(geomTailPoly m q).eval ((j + 1 : ℕ) : ℂ)‖ ≤
        q ^ (((m : ℝ) + 2) / 2) / (1 - q) := by
  have hA := hasSum_sq_geomTail m hq hq1
  have hB := hasSum_geometric_of_lt_one hq.le hq1
  set sq := Real.sqrt q with hsq
  have hsq0 : 0 < sq := Real.sqrt_pos.mpr hq
  have hsq2 : sq ^ 2 = q := Real.sq_sqrt hq.le
  set lam := sq ^ m with hlam
  have hlam0 : 0 < lam := pow_pos hsq0 m
  set ψ : ℕ → ℝ := fun j ↦ ‖(geomTailPoly m q).eval ((j + 1 : ℕ) : ℂ)‖ with hψ
  have hterm : ∀ j : ℕ, q ^ (j + 1) * ψ j ≤
      q / 2 * (lam * q ^ j + q ^ j * ψ j ^ 2 / lam) := by
    intro j
    have hqj : 0 ≤ q ^ j := pow_nonneg hq.le j
    have h : 0 ≤ q ^ j / lam * (lam - ψ j) ^ 2 := by positivity
    have e : q / 2 * (lam * q ^ j + q ^ j * ψ j ^ 2 / lam) - q ^ (j + 1) * ψ j =
        q / 2 * (q ^ j / lam * (lam - ψ j) ^ 2) := by
      field_simp; ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q / 2) h]
  have hsum : HasSum (fun j : ℕ ↦ q / 2 * (lam * q ^ j + q ^ j * ψ j ^ 2 / lam))
      (q / 2 * (lam * (1 - q)⁻¹ + q ^ m / (1 - q) / lam)) :=
    ((hB.mul_left lam).add (hA.div_const lam)).mul_left (q / 2)
  have hnn : ∀ j : ℕ, 0 ≤ q ^ (j + 1) * ψ j := fun j ↦ by positivity
  have hsumm : Summable (fun j : ℕ ↦ q ^ (j + 1) * ψ j) :=
    Summable.of_nonneg_of_le hnn hterm hsum.summable
  refine ⟨hsumm, (hsumm.tsum_le_tsum hterm hsum.summable).trans (le_of_eq ?_)⟩
  rw [hsum.tsum_eq]
  have hq1' : (0 : ℝ) < 1 - q := by linarith
  have hpow : q ^ (((m : ℝ) + 2) / 2) = q * lam := by
    have h1 : q ^ (((m : ℝ) + 2) / 2) = sq ^ (m + 2) := by
      rw [hsq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      congr 1
      push_cast
      ring
    rw [h1, pow_add, hsq2, hlam]
    ring
  rw [hpow]
  field_simp
  rw [hlam, ← pow_mul, mul_comm m 2, pow_mul, hsq2]
  ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem endpointTest_eval (m : ℕ) (q u : ℝ) (x : ℂ) :
    (endpointTest m q u).eval x = (geomTailPoly m q).eval ((x - u) / 2) := by
  rw [endpointTest, eval_comp]; congr 1; simp; ring

/-- On the grid, `f(n - 2k) = ψ(t - k)`. -/
theorem endpointTest_eval_grid {m n t : ℕ} (q : ℝ) (ht : 2 * t ≤ n) (k : ℕ) :
    (endpointTest m q ((n - 2 * t : ℕ) : ℝ)).eval ((n : ℂ) - 2 * k) =
      (geomTailPoly m q).eval ((t : ℂ) - k) := by
  rw [endpointTest_eval]; congr 1
  push_cast [Nat.cast_sub ht]; ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric Finset
open scoped ComplexConjugate

/-- `∏_{c ∈ s} (1 - c z)`. -/
noncomputable def oneSubProd (s : Multiset ℂ) : ℂ[X] := (s.map fun c ↦ 1 - C c * X).prod

theorem eval_oneSubProd (s : Multiset ℂ) (z : ℂ) :
    (oneSubProd s).eval z = (s.map fun c ↦ 1 - c * z).prod := by
  rw [oneSubProd, eval_multiset_prod, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro c _; simp

theorem roots_oneSubProd_inv (s : Multiset ℂ) (hs : ∀ α ∈ s, α ≠ 0) :
    (oneSubProd (s.map (·⁻¹))).roots = s := by
  rw [oneSubProd, Multiset.map_map, roots_multiset_prod]
  · rw [Multiset.bind_map]
    conv_rhs => rw [← Multiset.map_id' s, ← Multiset.bind_singleton]
    apply Multiset.bind_congr
    intro α hα
    simp only [Function.comp]
    have h : 1 - C α⁻¹ * X = C (-α⁻¹) * (X - C α) := by
      rw [mul_sub, ← C_mul]; field_simp [hs α hα]; simp [C_neg]; ring
    rw [h, roots_C_mul _ (neg_ne_zero.mpr (inv_ne_zero (hs α hα))), roots_X_sub_C]
  · rw [Multiset.mem_map]; rintro ⟨α, _, h⟩
    have := congrArg (eval 0) h; simp at this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem monic_rootCompl (P : ℂ[X]) (Z : Finset ℂ) : (rootCompl P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

/-- The component of a sequence on a set of roots has the corresponding factor of the minimal
polynomial as its minimal polynomial. -/
theorem IsMinimalPolynomial.component {P : ℂ[X]} {y : ℤ → ℂ} (hP : IsMinimalPolynomial y P)
    (Z : Finset ℂ) : IsMinimalPolynomial (seqComponent P Z y) (rootPart P Z) := by
  obtain ⟨h1, h2, _⟩ := seqComponent_spec hP.1 hP.2.1 Z
  refine ⟨monic_rootPart P Z, h1, fun Q hQ ↦ ?_⟩
  have hdiv : P ∣ Q * rootCompl P Z := by
    apply hP.2.2
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ h2 ⊢
    have e : (aeval sequenceShift (Q * rootCompl P Z)) y =
        (aeval sequenceShift (Q * rootCompl P Z)) (seqComponent P Z y) +
          (aeval sequenceShift (Q * rootCompl P Z)) (y - seqComponent P Z y) := by
      rw [← map_add]; congr 1; abel
    have e1 : (aeval sequenceShift (Q * rootCompl P Z)) (seqComponent P Z y) = 0 := by
      rw [mul_comm, map_mul, Module.End.mul_apply, hQ, map_zero]
    have e2 : (aeval sequenceShift (Q * rootCompl P Z)) (y - seqComponent P Z y) = 0 := by
      rw [map_mul, Module.End.mul_apply, h2, map_zero]
    rw [e, e1, e2, add_zero]
  have hPZ := monic_eq_rootPart_mul_rootCompl hP.1 Z
  have h' : rootPart P Z * rootCompl P Z ∣ Q * rootCompl P Z := by rw [← hPZ]; exact hdiv
  exact (mul_dvd_mul_iff_right (monic_rootCompl P Z).ne_zero).mp h'

theorem isCoprime_X_sub_C_pow_of_eval_ne {a : ℂ} {Q : ℂ[X]} (h : Q.eval a ≠ 0) (m : ℕ) :
    IsCoprime ((X - C a) ^ m) Q :=
  IsCoprime.pow_left ((Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C a)).mpr
    (fun hd ↦ h (dvd_iff_isRoot.mp hd)))

theorem isCoprime_rootPart_of_eval_ne {P Q : ℂ[X]} {Z : Finset ℂ}
    (h : ∀ a ∈ Z, Q.eval a ≠ 0) : IsCoprime (rootPart P Z) Q :=
  IsCoprime.prod_left fun a ha ↦ isCoprime_X_sub_C_pow_of_eval_ne (h a ha) _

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

include F in
theorem sigma_pos : 0 < W.sigma := by linarith [F.eta_pos, F.eta_le]

end FilterData
namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mem_retained {a : ℂ} : a ∈ F.retained ↔ a ∈ C.Pc.roots ∧ rootDrift a ≤ η := by
  simp [FilterData.retained]

theorem Cf_eq_oneSubProd : F.Cf = oneSubProd ((Finset.univ.val.map F.lam).map (·⁻¹)) := by
  rw [FilterData.Cf, filterPoly, oneSubProd, Multiset.map_map, Multiset.map_map]; rfl

theorem roots_Cf : F.Cf.roots = C.Pc.roots.filter (fun a ↦ η < rootDrift a) := by
  rw [F.Cf_eq_oneSubProd, roots_oneSubProd_inv]
  · exact F.lam_spec
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
    exact F.lam_ne_zero i

theorem Cf_ne_zero : F.Cf ≠ 0 := by
  intro h
  have : F.Cf.eval 0 = 1 := by
    rw [F.Cf_eq_oneSubProd, eval_oneSubProd]
    simp only [mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow]
  rw [h, eval_zero] at this; exact zero_ne_one this

theorem retained_eval_Cf_ne {a : ℂ} (ha : a ∈ F.retained) : F.Cf.eval a ≠ 0 := by
  intro h
  have hr : a ∈ F.Cf.roots := (mem_roots F.Cf_ne_zero).mpr h
  rw [F.roots_Cf, Multiset.mem_filter] at hr
  have := (F.mem_retained.mp ha).2
  linarith [hr.2]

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

theorem isCoprime_Pret_Cf : IsCoprime F.Pret F.Cf :=
  isCoprime_rootPart_of_eval_ne fun _ ha ↦ F.retained_eval_Cf_ne ha

theorem isCoprime_Pret_Df : IsCoprime F.Pret F.Df :=
  isCoprime_rootPart_of_eval_ne fun _ ha ↦ F.retained_eval_Df_ne ha

theorem yret_minimal : IsMinimalPolynomial F.yret F.Pret :=
  C.minimal_complex.component F.retained

theorem hermite_spec : F.Pret ∣ F.Df * F.hermite - F.Cf := by
  apply Classical.epsilon_spec (p := fun R : ℂ[X] ↦ F.Pret ∣ F.Df * R - F.Cf)
  obtain ⟨u, w, h⟩ := F.isCoprime_Pret_Df
  exact ⟨w * F.Cf, ⟨-u * F.Cf, by linear_combination F.Cf * h⟩⟩

theorem aeval_Pret_yret : aeval sequenceShift F.Pret F.yret = 0 :=
  twoSidedPolynomialRecurrence_iff_aeval.mp F.yret_minimal.2.1

theorem Df_v : aeval sequenceShift F.Df F.v = aeval sequenceShift F.Cf F.yret := by
  obtain ⟨q, hq⟩ := F.hermite_spec
  rw [FilterData.v, ← Module.End.mul_apply, ← map_mul,
    show F.Df * F.hermite = F.Cf + F.Pret * q by linear_combination hq, map_add,
    LinearMap.add_apply, mul_comm, map_mul, Module.End.mul_apply, F.aeval_Pret_yret, map_zero,
    add_zero]

theorem v_minimal : IsMinimalPolynomial F.v F.Pret := by
  refine ⟨monic_rootPart _ _, ?_, fun Q hQ ↦ ?_⟩
  · rw [twoSidedPolynomialRecurrence_iff_aeval, FilterData.v, ← Module.End.mul_apply,
      ← map_mul, mul_comm, map_mul, Module.End.mul_apply, F.aeval_Pret_yret, map_zero]
  · rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ
    have h1 : TwoSidedPolynomialRecurrence F.yret (Q * F.Cf) := by
      rw [twoSidedPolynomialRecurrence_iff_aeval, map_mul, Module.End.mul_apply, ← F.Df_v,
        ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hQ, map_zero]
    exact F.isCoprime_Pret_Cf.dvd_of_dvd_mul_right (F.yret_minimal.2.2 _ h1)

theorem v_annihilated (A : ShortAnnihilator C) :
    TwoSidedPolynomialRecurrence F.v A.Ac := by
  have h1 : F.Pret ∣ C.Pc := ⟨rootCompl C.Pc F.retained,
    monic_eq_rootPart_mul_rootCompl C.Pc_monic F.retained⟩
  exact F.v_minimal.2.1.of_dvd (h1.trans A.dvd_complex)

end FilterData

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem choose_ratio_le {N t s : ℕ} (h2t : 2 * t < N) (hs : s ≤ t) :
    (N.choose (t - s) : ℝ) ≤ N.choose t * ((t : ℝ) / (N - t)) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs' : s ≤ t := by omega
    have hNt : (0 : ℝ) < N - t := by
      have : (t : ℝ) < N := by exact_mod_cast (by omega : t < N)
      linarith
    have hrec : (N.choose (t - (s + 1)) : ℝ) * (N - t + s + 1) =
        N.choose (t - s) * (t - s) := by
      have h := Nat.choose_succ_right_eq N (t - (s + 1))
      rw [show t - (s + 1) + 1 = t - s by omega] at h
      have h' : ((N.choose (t - s) * (t - s) : ℕ) : ℝ) =
          ((N.choose (t - (s + 1)) * (N - (t - (s + 1))) : ℕ) : ℝ) := by rw [h]
      push_cast [Nat.cast_sub (by omega : t - (s + 1) ≤ N), Nat.cast_sub (by omega : s + 1 ≤ t),
        Nat.cast_sub hs'] at h'
      linear_combination -h'
    have hratio : ((t : ℝ) - s) / (N - t + s + 1) ≤ t / (N - t) := by
      rw [div_le_div_iff₀ (by positivity) hNt]
      have : (s : ℝ) ≥ 0 := Nat.cast_nonneg s
      nlinarith
    have hpos : (0 : ℝ) < N - t + s + 1 := by positivity
    have heq : (N.choose (t - (s + 1)) : ℝ) = N.choose (t - s) * ((t - s) / (N - t + s + 1)) := by
      field_simp; linarith [hrec]
    rw [heq, pow_succ]
    have h0 : (0 : ℝ) ≤ (t - s) / (N - t + s + 1) := by
      apply div_nonneg _ hpos.le
      have : (s : ℝ) ≤ t := by exact_mod_cast hs'
      linarith
    calc (N.choose (t - s) : ℝ) * ((t - s) / (N - t + s + 1))
        ≤ N.choose t * ((t : ℝ) / (N - t)) ^ s * ((t : ℝ) / (N - t)) :=
          mul_le_mul (ih hs') hratio h0 (by positivity)
      _ = _ := by ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

/-- `C(n, t + s) ≤ C(n, t) ((n - t)/t)^s`. -/
theorem choose_ratio_up {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (s : ℕ) :
    (n.choose (t + s) : ℝ) ≤ n.choose t * (((n : ℝ) - t) / t) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hrec : (n.choose (t + s + 1) : ℝ) * (t + s + 1) = n.choose (t + s) * (n - (t + s)) := by
      have := Nat.choose_succ_right_eq n (t + s)
      by_cases h : t + s ≤ n
      · have h' : ((n - (t + s) : ℕ) : ℝ) = n - (t + s) := by push_cast [Nat.cast_sub h]; ring
        rw [← h']; exact_mod_cast this
      · push Not at h
        rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hratio : (n.choose (t + s + 1) : ℝ) ≤ n.choose (t + s) * (((n : ℝ) - t) / t) := by
      by_cases h : t + s ≤ n
      · have hpos : (0 : ℝ) < t + s + 1 := by positivity
        rw [← mul_le_mul_iff_left₀ hpos, hrec]
        have h0 : (0 : ℝ) ≤ n.choose (t + s) := by positivity
        have h1 : ((n : ℝ) - (t + s)) ≤ ((n : ℝ) - t) / t * (t + s + 1) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          have : (t + s : ℝ) ≤ n := by exact_mod_cast h
          have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          nlinarith
        calc (n.choose (t + s) : ℝ) * (n - (t + s)) ≤ n.choose (t + s) * (((n : ℝ) - t) / t *
              (t + s + 1)) := mul_le_mul_of_nonneg_left h1 h0
          _ = _ := by ring
      · push Not at h
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp only [Nat.cast_zero]
        have : (0 : ℝ) ≤ ((n : ℝ) - t) / t := by
          have : (t : ℝ) ≤ n := by exact_mod_cast htn
          exact div_nonneg (by linarith) (by linarith)
        positivity
    have hq0 : (0 : ℝ) ≤ ((n : ℝ) - t) / t := by
      have : (t : ℝ) ≤ n := by exact_mod_cast htn
      exact div_nonneg (by linarith) (by positivity)
    calc (n.choose (t + (s + 1)) : ℝ) = n.choose (t + s + 1) := by rw [add_assoc]
      _ ≤ n.choose (t + s) * (((n : ℝ) - t) / t) := hratio
      _ ≤ n.choose t * (((n : ℝ) - t) / t) ^ s * (((n : ℝ) - t) / t) :=
          mul_le_mul_of_nonneg_right ih hq0
      _ = _ := by rw [pow_succ]; ring

variable {W : WorkingBlock C} {η : ℝ}

/-- Step 1 of Theorem `thm:endpoint-comparison`: the main term. -/
theorem endpoint_step1__sol (F : FilterData C W η) (A : ShortAnnihilator C) {m : ℕ} (hm1 : 1 ≤ m)
    (ht1 : 1 ≤ W.t) (hnb : W.t + A.Ac.natDegree < n / 2)
    (hqinv : W.qt⁻¹ ≤ Real.exp (2.01 * W.kappa))
    (hXb : ∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤ Real.exp (ellOf n)) {H₀ : ℝ}
    (hEc1 : ∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖F.E ((n : ℤ) - W.t - s)‖ ≤ Real.exp (H₀ - 64 * W.kappa * s))
    {ω : ℂ} (hEt : F.E W.t = W.e + ω) (hωt : ‖ω‖ ≤ Real.exp (H₀ - 64 * W.bigS)) :
    ‖∑ k ∈ range (n / 2 + 1),
        (A.Ac * testGF n (endpointTest m W.qt ((n - 2 * W.t : ℕ) : ℝ))).coeff k *
        F.E k - (-1) ^ W.t * (n.choose W.t : ℝ) * (A.Ac.coeff 0 * W.e)‖ ≤
      (n.choose W.t : ℝ) * (W.qt ^ (((m : ℝ) + 2) / 2) / (1 - W.qt) *
        (coeffL1Norm A.Ac * Real.exp (ellOf n)) +
        coeffL1Norm A.Ac * Real.exp (H₀ - 32 * W.bigS) +
        ((n / 2 : ℕ) : ℝ) * ((24 * (1 + (1 - W.qt) * (17 / 2 * ((n - 2 * W.t : ℕ) : ℝ)) / m)) ^ m *
          Real.exp (1.005 * W.bigS)) * (coeffL1Norm A.Ac * Real.exp (H₀ - 32 * W.bigS))) := by
  have h2t := W.two_t_lt
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hκ0 : 0 ≤ W.kappa := by rw [WorkingBlock.kappa]; positivity
  have hWu : W.u = n - 2 * W.t := rfl
  have huR' : (W.u : ℝ) = n - 2 * W.t := by
    rw [hWu]; push_cast [Nat.cast_sub h2t.le]; ring
  have hu2 : (2 : ℝ) ≤ W.u := by
    have : 2 ≤ n - 2 * W.t := by omega
    rw [hWu]; exact_mod_cast this
  have htn : (W.t : ℝ) < n - W.t := by
    have : (2 * W.t : ℝ) < n := by exact_mod_cast h2t
    linarith
  -- the parameters of the test
  have hq0 : 0 < W.qt := div_pos (by exact_mod_cast ht1) (by linarith)
  have hq1 : W.qt < 1 := (div_lt_one (by linarith)).mpr htn
  have huR : (W.u : ℝ) = ((n - 2 * W.t : ℕ) : ℝ) := rfl
  have hSg : W.bigS = W.kappa * W.u := by
    rw [WorkingBlock.bigS, WorkingBlock.kappa]; ring
  set ψ := geomTailPoly (m) W.qt with hψ
  set f := endpointTest (m) W.qt ((n - 2 * W.t : ℕ) : ℝ) with hf
  set T := testGF n f with hT
  set B : ℝ := (n.choose W.t : ℝ) with hB
  have hB0 : 0 < B := by rw [hB]; exact_mod_cast Nat.choose_pos (by omega)
  have hTcoeff : ∀ l : ℕ, l ≤ n →
      T.coeff l = (-1 : ℂ) ^ l * (n.choose l : ℂ) * ψ.eval ((W.t : ℂ) - l) := by
    intro l hl
    rw [hT, coeff_testGF, ite_eq_left hl, hf, endpointTest_eval_grid _ h2t.le l]
  have hψ0 : ψ.eval 0 = 1 := (geomTailPoly_basic _ hq0 hq1).2
  have hTt : T.coeff W.t = (-1) ^ W.t * B := by
    rw [hTcoeff W.t (by omega), sub_self, hψ0, mul_one, hB]; push_cast; ring
  set Tl : ℝ := W.qt ^ ((((m : ℕ) : ℝ) + 2) / 2) / (1 - W.qt) with hTl
  have hTlow : ∑ l ∈ range W.t, ‖T.coeff l‖ ≤ B * Tl := by
    obtain ⟨hsum, htsum⟩ := geometric_tails_sum (m) hq0 hq1
    rw [← sum_range_reflect]
    calc ∑ j ∈ range W.t, ‖T.coeff (W.t - 1 - j)‖
        ≤ ∑ j ∈ range W.t, B * (W.qt ^ (j + 1) * ‖ψ.eval ((j + 1 : ℕ) : ℂ)‖) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj' := mem_range.mp hj
          rw [hTcoeff _ (by omega), norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, Complex.norm_natCast]
          have hc := choose_ratio_le (N := n) (t := W.t) (s := j + 1) h2t (by omega)
          rw [show W.t - (j + 1) = W.t - 1 - j by omega] at hc
          have he : (W.t : ℂ) - ((W.t - 1 - j : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) := by
            rw [show W.t - 1 - j = W.t - (j + 1) by omega, Nat.cast_sub (by omega : j + 1 ≤ W.t)]
            push_cast; ring
          rw [he, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = B * ∑ j ∈ range W.t, W.qt ^ (j + 1) * ‖ψ.eval ((j + 1 : ℕ) : ℂ)‖ := by rw [mul_sum]
      _ ≤ B * Tl := by
          refine mul_le_mul_of_nonneg_left ?_ hB0.le
          exact (hsum.sum_le_tsum _ fun j _ ↦ by positivity).trans htsum
  -- growth of the test to the right of `t`
  set Vf : ℝ := (24 * (1 + (1 - W.qt) * (17 / 2 * ((n - 2 * W.t : ℕ) : ℝ)) / m)) ^
    m with hVf
  have hVf0 : 0 ≤ Vf := by
    rw [hVf]; have : 0 ≤ 1 - W.qt := by linarith
    positivity
  have hnbt : ((n / 2 : ℕ) : ℝ) - W.t ≤ W.u / 2 := by
    have h1 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
    have h2 : (W.u : ℝ) = n - 2 * W.t := by
      rw [huR]; push_cast [Nat.cast_sub h2t.le]; ring
    linarith
  set Vh : ℝ := Vf * Real.exp (1.005 * W.bigS) with hVh
  have hThigh : ∀ l, W.t < l → l ≤ n / 2 → ‖T.coeff l‖ ≤ B * Vh := by
    intro l hl1 hl2
    rw [hTcoeff l (by omega), norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    have hc := choose_ratio_up (n := n) ht1 (by omega) (l - W.t)
    rw [show W.t + (l - W.t) = l by omega] at hc
    have hqinv' : ((n : ℝ) - W.t) / W.t = W.qt⁻¹ := by rw [WorkingBlock.qt, inv_div]
    rw [hqinv'] at hc
    have hpow : W.qt⁻¹ ^ (l - W.t) ≤ Real.exp (1.005 * W.bigS) := by
      calc W.qt⁻¹ ^ (l - W.t) ≤ Real.exp (2.01 * W.kappa) ^ (l - W.t) :=
            pow_le_pow_left₀ (inv_pos.mpr hq0).le hqinv _
        _ = Real.exp (2.01 * W.kappa * (l - W.t : ℕ)) := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (1.005 * W.bigS) := by
            rw [Real.exp_le_exp, hSg]
            have : ((l - W.t : ℕ) : ℝ) ≤ W.u / 2 := by
              rw [Nat.cast_sub hl1.le]
              have : (l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hl2
              linarith
            nlinarith
    have hψl : ‖ψ.eval ((W.t : ℂ) - l)‖ ≤ Vf := by
      refine (geometric_tails_local hm1 hq0 hq1 (V₀ := 17 / 2 * ((n - 2 * W.t : ℕ) : ℝ))
        (by rw [← huR]; linarith) ?_).trans ?_
      · rw [show (W.t : ℂ) - l = -(((l - W.t : ℕ) : ℝ) : ℂ) by
          push_cast [Nat.cast_sub hl1.le]; ring, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg _), ← huR]
        have : ((l - W.t : ℕ) : ℝ) ≤ W.u / 2 := by
          rw [Nat.cast_sub hl1.le]
          have : (l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hl2
          linarith
        linarith
      · rw [hVf]
        refine pow_le_pow_left₀ (by have : 0 ≤ 1 - W.qt := by linarith
                                    positivity) ?_ _
        have : 0 ≤ 1 + (1 - W.qt) * (17 / 2 * ((n - 2 * W.t : ℕ) : ℝ)) / m := by
          have : 0 ≤ 1 - W.qt := by linarith
          positivity
        linarith
    calc (n.choose l : ℝ) * ‖ψ.eval ((W.t : ℂ) - l)‖
        ≤ (B * W.qt⁻¹ ^ (l - W.t)) * Vf := mul_le_mul hc hψl (norm_nonneg _) (by positivity)
      _ ≤ (B * Real.exp (1.005 * W.bigS)) * Vf := by gcongr
      _ = B * Vh := by rw [hVh]; ring
  -- the defects strictly between `t` and `n̄`
  have hEmid : ∀ k : ℕ, W.t < k → k ≤ n / 2 → ‖F.E k‖ ≤ Real.exp (H₀ - 32 * W.bigS) := by
    intro k hk1 hk2
    have hk3 : k < n - W.t := by omega
    have h := hEc1 (n - W.t - k) (by omega) (by rw [hWu]; omega)
    rw [show ((n : ℤ) - W.t - ((n - W.t - k : ℕ) : ℤ)) = k by
      push_cast [Nat.cast_sub (show W.t ≤ n by omega), Nat.cast_sub hk3.le]; ring] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have : (W.u : ℝ) / 2 ≤ ((n - W.t - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk3.le, Nat.cast_sub (show W.t ≤ n by omega)]
      have : (k : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hk2
      linarith
    rw [hSg]; nlinarith
  have hSg0 : 0 ≤ W.bigS := by rw [WorkingBlock.bigS]; positivity
  have hω' : ‖ω‖ ≤ Real.exp (H₀ - 32 * W.bigS) :=
    hωt.trans (Real.exp_le_exp.mpr (by linarith))
  have hv : ∀ l : ℤ, ∑ i ∈ range (A.Ac.natDegree + 1), A.Ac.coeff i * F.v (l + i) = 0 := by
    intro l
    have h := F.v_annihilated A l
    rw [Polynomial.sum_over_range _ (fun _ ↦ by simp)] at h
    rw [← h]; exact sum_congr rfl fun i _ ↦ by ring
  have hmain := main_term_bound (n := n) (t := W.t) (N := n / 2) (A := A.Ac) (T := T) (E := F.E)
    (X := F.X) (v := F.v) (e := W.e) (ω := ω) hnb (Nat.div_le_self _ _) (fun _ ↦ rfl) hv hXb hEt
    hω' (Real.exp_pos _).le hEmid hTlow hTt hB0.le hThigh (by positivity) (Real.exp_pos _).le
  exact hmain

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.endpoint_step1__sol := @SymBoolFunc.endpoint_step1__sol
