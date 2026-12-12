-- Prove2me | solution 1 for SymBoolFunc.far_sector
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:04:05.229402+00:00
-- url     : https://prove2.me/submissions/2d56c934-115e-412b-bf63-25632875fb5f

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
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Theorems.hex_55.hex_50.Thm_SymBoolFunc_averaged_rays
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
import Theorems.hex_44.hex_69.Thm_SymBoolFunc_far_sector_core
import Theorems.hex_02.hex_e3.Thm_SymBoolFunc_filtered_defect_heights_prime
import Theorems.hex_21.hex_c3.Thm_SymBoolFunc_short_annihilator
import Theorems.hex_a8.hex_a2.Thm_SymBoolFunc_standing_bounds
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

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

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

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

/-- For large `Λ`, the central block has length at least `3d - 1`, so a short annihilator
exists (Section 5.1). -/
theorem exists_shortAnnihilator :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S),
      Nonempty (ShortAnnihilator C) := by
  have hc1 : 0 < cOne := by unfold cOne; positivity
  filter_upwards [eventually_ge_atTop (max 1 (3 * CDeg / cOne))] with Λs hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛ2 : 3 * CDeg / cOne ≤ Λs := le_trans (le_max_right _ _) hΛ
  filter_upwards [eventually_scale_comparison hΛ1] with n hsc
  obtain ⟨hM2, _, _, hΛlo, _, _⟩ := hsc
  intro S C
  have hℓ1 := ellOf_gt_one n
  -- the block is long enough
  have h3d : 3 * C.P.natDegree ≤ C.len := by
    have hdeg := C.degree_le
    have hlen := C.len_ge
    have hu : uZero Λs n = cOne * scaleLam Λs n * (scaleM Λs n : ℝ) ^ 2 * ellOf n := by
      unfold uZero
      rw [show scaleR Λs n = scaleLam Λs n * ellOf n by
        rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp]
      ring
    have hΛd : 3 * CDeg ≤ cOne * Λs := by rw [div_le_iff₀ hc1] at hΛ2; linarith
    have hM0 : (0 : ℝ) ≤ (scaleM Λs n : ℝ) ^ 2 * ellOf n := by positivity
    have h1 : (3 * C.P.natDegree : ℝ) ≤ uZero Λs n := by
      rw [hu]
      calc (3 * C.P.natDegree : ℝ) ≤ 3 * (CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n) := by
            linarith
        _ = 3 * CDeg * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by ring
        _ ≤ cOne * Λs * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ ≤ cOne * scaleLam Λs n * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ = _ := by ring
    exact_mod_cast h1.trans hlen
  have hcent := C.centered
  obtain ⟨A, h1, h2, h3, h4⟩ := short_annihilator C.minimal C.degree_pos C.start (by
    intro i hi
    have hag := C.agree (C.start + i) (by omega) (by omega)
    have hs := signWord_eq_one_or S.F (k := ((C.start + i : ℕ) : ℤ)) (by positivity) (by omega)
    simp only [Standing.Z] at hag
    push_cast at hag hs
    rcases hs with h | h
    · left; rw [h] at hag; exact_mod_cast hag
    · right; rw [h] at hag; exact_mod_cast hag)
  exact ⟨⟨A, h1, h2, h3, h4⟩⟩

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem CentralData.Pc_eval_zero_ne (C : CentralData S) : C.Pc.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact C.minimal_complex.coeff_zero_ne_zero

theorem standingBoundsHold : StandingBoundsHold standingConsts :=
  Classical.epsilon_spec standing_bounds

/-- `A_θ = C_A M² ℓ`. -/
noncomputable def Atheta (Λs : ℝ) (n : ℕ) : ℝ := standingConsts.CA * (scaleM Λs n : ℝ) ^ 2 * ellOf n

/-- `B_θ = C_B M ℓ`. -/
noncomputable def Btheta (Λs : ℝ) (n : ℕ) : ℝ := standingConsts.CB * scaleM Λs n * ellOf n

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

end FilterData

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem Pret_roots : ∀ a ∈ F.Pret.roots, Real.exp (-η) ≤ ‖a‖ ∧ ‖a‖ ≤ Real.exp η := by
  classical
  intro a ha
  have hP0 : F.Pret ≠ 0 := (monic_rootPart _ _).ne_zero
  have hroot := (mem_roots hP0).mp ha
  rw [IsRoot, FilterData.Pret, rootPart, eval_prod] at hroot
  obtain ⟨b, hb, hb0⟩ := prod_eq_zero_iff.mp hroot
  rw [eval_pow, eval_sub, eval_X, eval_C] at hb0
  have hab : a = b := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hb0)
  subst hab
  obtain ⟨ha1, ha2⟩ := F.mem_retained.mp hb
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha1
    exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp ha1)
  have hn := norm_pos_iff.mpr ha0
  have hl := abs_le.mp ha2
  constructor
  · calc Real.exp (-η) ≤ Real.exp (Real.log ‖a‖) := Real.exp_le_exp.mpr (by linarith [hl.1])
      _ = ‖a‖ := Real.exp_log hn
  · calc ‖a‖ = Real.exp (Real.log ‖a‖) := (Real.exp_log hn).symm
      _ ≤ Real.exp η := Real.exp_le_exp.mpr hl.2

end FilterData

theorem cOne_pos : 0 < cOne := by unfold cOne; positivity

theorem cEta_pos : 0 < cEta := by
  unfold cEta; have := cOne_pos; positivity

theorem hgtCK_pos : 0 < hgtCK := by
  unfold hgtCK; have := standingConsts.CT_pos; have := cOne_pos; have := cEta_pos; positivity

theorem hgtC1_ge : 40 / cOne ≤ hgtC1 := by
  have hc1 := cOne_pos
  have h1 : 0 ≤ Real.log (4 * CDeg) := Real.log_nonneg (by have := one_le_CDeg; linarith)
  have h2 := standingConsts.Ch_pos
  have h3 := hgtCK_pos
  unfold hgtC1
  have : (Real.log (4 * CDeg) + 10 + standingConsts.Ch) * (4 / cOne) ≥ 10 * (4 / cOne) := by
    gcongr; linarith
  have h4 : 0 ≤ 2 * standingConsts.Ch / cOne := by positivity
  linarith [show 10 * (4 / cOne) = 40 / cOne by ring]

theorem cEta_le : cEta ≤ 1 / 400 := by
  unfold cEta; have := min_le_left 1 cOne; linarith

theorem heights_constants :
    0 ≤ hgtC1 ∧ hgtC1 ≤ hgtC2 ∧ hgtC2 ≤ hgtCE ∧ hgtC3 + 4 / cOne ≤ hgtCE ∧ hgtCf ≤ hgtCE := by
  have hc1 := cOne_pos
  have hcη := cEta_pos
  have hCK := hgtCK_pos
  have hCD := one_le_CDeg
  have hCh := standingConsts.Ch_pos
  -- comparison of the constants
  have hC1n : 0 ≤ hgtC1 := le_trans (by positivity) hgtC1_ge
  have hC12 : hgtC1 ≤ hgtC2 := by
    unfold hgtC2; have : 0 ≤ 16 / cOne := by positivity
    linarith
  have hlog16 : 0 ≤ Real.log (16 * CDeg / cOne + 1) := Real.log_nonneg (by
    have : 0 ≤ 16 * CDeg / cOne := by positivity
    linarith)
  have hC3n : 0 ≤ hgtC3 := by
    unfold hgtC3
    have : 0 ≤ (Real.log (16 * CDeg / cOne + 1) + 5 + standingConsts.Ch) * (4 / cOne) := by
      positivity
    have : 0 ≤ 64 * standingConsts.Ch / cOne := by positivity
    linarith
  have hlogf1 : 0 ≤ Real.log (2 * CDeg) := Real.log_nonneg (by linarith)
  have hlogf2 : 0 ≤ Real.log (1 / (4 * cEta ^ 2)) := Real.log_nonneg (by
    have := cEta_le
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hCfn : 0 ≤ hgtCf := by
    unfold hgtCf
    have : 0 ≤ standingConsts.Ch / cEta := by positivity
    linarith
  have hC2n : 0 ≤ hgtC2 := hC1n.trans hC12
  have hCE2 : hgtC2 ≤ hgtCE := by
    unfold hgtCE; have : 0 ≤ 4 / cOne := by positivity
    linarith
  have hCE3 : hgtC3 + 4 / cOne ≤ hgtCE := by unfold hgtCE; linarith
  have hCEf : hgtCf ≤ hgtCE := by
    unfold hgtCE; have : 0 ≤ 4 / cOne := by positivity
    linarith
  exact ⟨hC1n, hC12, hCE2, hCE3, hCEf⟩

theorem hgtCE_pos : 0 < hgtCE := by
  obtain ⟨hC1n, hC12, hCE2, -, -⟩ := heights_constants
  have h1 := hgtC1_ge
  have : 0 < 40 / cOne := by have := cOne_pos; positivity
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped Real Interval ComplexConjugate

theorem norm_eval_le_polyDiskNorm (G : ℂ[X]) {r : ℝ} {x : ℂ} (hx : ‖x‖ ≤ r) :
    ‖G.eval x‖ ≤ polyDiskNorm G r := by
  refine le_csSup ?_ ⟨x, by simpa using hx, rfl⟩
  exact (isCompact_closedBall 0 r).bddAbove_image
    (G.continuous.norm).continuousOn

theorem rootAngle_inv (a : ℂ) : rootAngle a⁻¹ = rootAngle a := by
  unfold rootAngle
  rw [neg_inv, Complex.arg_inv]
  split_ifs with h
  · rw [h]
  · rw [abs_neg]

theorem norm_bounds_drift {a : ℂ} {η : ℝ} (h : Real.exp (-η) ≤ ‖a‖ ∧ ‖a‖ ≤ Real.exp η) :
    rootDrift a ≤ η := by
  have hpos : 0 < ‖a‖ := (Real.exp_pos _).trans_le h.1
  rw [rootDrift, abs_le]
  constructor
  · have := Real.log_le_log (Real.exp_pos _) h.1; rwa [Real.log_exp] at this
  · have := Real.log_le_log hpos h.2; rwa [Real.log_exp] at this

theorem far_const_arith {M ℓ τ cη CE CG CA CB : ℝ} (hM : 2 ≤ M) (hℓ : 1 ≤ ℓ) (hcη : 0 < cη)
    (hτ : 4 * cη / M ≤ τ) (hτ1 : τ ≤ 1 / 16) (hCE : 0 ≤ CE) (hCG : 0 ≤ CG) (hCB : 0 ≤ CB) :
    (4 * π + 4 * τ) / (2 * π) *
        (Real.exp (CE * M * ℓ) * Real.exp (CG * (CA * M ^ 2 * ℓ * τ + CB * M * ℓ))) *
          Real.exp (τ / 2) ≤
      Real.exp (((3 + CE + CG * CB) / (4 * cη) + CG * CA + 1) * M ^ 2 * ℓ * τ) := by
  have hπ := Real.pi_gt_three
  have hM0 : 0 < M := by linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have h3 : (4 * π + 4 * τ) / (2 * π) ≤ Real.exp 2 := by
    have : (4 * π + 4 * τ) / (2 * π) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 := Real.add_one_le_exp 2
    linarith
  have hMτ : 1 ≤ M * τ / (4 * cη) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ hM0] at hτ
    linarith
  have hMℓ : 1 ≤ M * ℓ := by nlinarith
  have hkey : 3 + CE * M * ℓ + CG * CB * M * ℓ ≤ (3 + CE + CG * CB) / (4 * cη) * M ^ 2 * ℓ * τ := by
    have h1 : 3 + CE * M * ℓ + CG * CB * M * ℓ ≤ (3 + CE + CG * CB) * (M * ℓ) := by
      have := mul_le_mul_of_nonneg_left hMℓ (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith
    have h2 : (3 + CE + CG * CB) * (M * ℓ) ≤ (3 + CE + CG * CB) * (M * ℓ) * (M * τ / (4 * cη)) :=
      le_mul_of_one_le_right (by positivity) hMτ
    calc 3 + CE * M * ℓ + CG * CB * M * ℓ ≤ (3 + CE + CG * CB) * (M * ℓ) * (M * τ / (4 * cη)) :=
          h1.trans h2
      _ = (3 + CE + CG * CB) / (4 * cη) * M ^ 2 * ℓ * τ := by field_simp
  calc (4 * π + 4 * τ) / (2 * π) *
        (Real.exp (CE * M * ℓ) * Real.exp (CG * (CA * M ^ 2 * ℓ * τ + CB * M * ℓ))) *
          Real.exp (τ / 2)
      ≤ Real.exp 2 * (Real.exp (CE * M * ℓ) *
          Real.exp (CG * (CA * M ^ 2 * ℓ * τ + CB * M * ℓ))) * Real.exp 1 := by
        gcongr; linarith
    _ = Real.exp (3 + CE * M * ℓ + CG * CB * M * ℓ + CG * CA * M ^ 2 * ℓ * τ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ M ^ 2 * ℓ * τ := by positivity
        nlinarith

theorem enum_multiset (s : Multiset ℂ) :
    ∃ (N : ℕ) (b : Fin N → ℂ), (∀ f : ℂ → ℝ, ∑ j, f (b j) = (s.map f).sum) ∧
      (∀ p : ℂ → Prop, ∀ _ : DecidablePred p,
        ((Finset.univ.filter fun j ↦ p (b j)).card = (s.filter p).card)) ∧
      (∀ z ∈ s, ∃ j, b j = z) ∧ (∀ j, b j ∈ s) := by
  refine ⟨s.toList.length, fun j ↦ s.toList[j.1], fun f ↦ ?_, fun p _ ↦ ?_, fun z hz ↦ ?_,
    fun j ↦ ?_⟩
  · rw [Fin.sum_univ_fun_getElem, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  · have key : ∀ t : Multiset ℂ, (t.map fun x ↦ if p x then (1 : ℕ) else 0).sum =
        Multiset.card (t.filter p) := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih => by_cases h : p a <;> simp [h, ih, add_comm]
    rw [Finset.card_filter, Fin.sum_univ_fun_getElem (f := fun x ↦ if p x then 1 else 0),
      ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList, key]
  · obtain ⟨i, hi, h⟩ := List.getElem_of_mem (Multiset.mem_toList.mpr hz)
    exact ⟨⟨i, hi⟩, h⟩
  · exact Multiset.mem_toList.mp (List.getElem_mem _)

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

open Complex in
/-- Lemma `lem:far-sector`. -/
theorem far_sector__sol :
    ∃ CF : ℝ, 0 < CF ∧ ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n)
      (C : CentralData S) (W : WorkingBlock C) (η : ℝ), W.Admissible η →
      ∀ (F : FilterData C W η) (τ α₁ : ℝ), 4 * η ≤ τ → 4 * τ ≤ α₁ → α₁ + 4 * τ ≤ 1 / 16 →
        ∃ α, IsFarAngle CF F τ α₁ α := by
  obtain ⟨CG, hCG, hAR⟩ := averaged_rays
  have hCE := hgtCE_pos
  have hCA := standingConsts.CA_pos
  have hCB := standingConsts.CB_pos
  have hcη := cEta_pos
  refine ⟨(3 + hgtCE + CG * standingConsts.CB) / (4 * cEta) + CG * standingConsts.CA + 1,
    by positivity, ?_⟩
  filter_upwards [filtered_defect_heights_prime, standingBoundsHold, exists_shortAnnihilator,
    eventually_ge_atTop (1 : ℝ)] with Λs hH hstb hsa hΛ1
  filter_upwards [hH, hstb, hsa, eventually_scale_comparison hΛ1, eventually_gt_atTop 0]
    with n hH hstb hsa hsc hn0
  intro S C W η hadm F τ α₁ h4η h4τ hα₁
  obtain ⟨A⟩ := hsa S C
  obtain ⟨-, -, -, -, -, hf⟩ := hH S C W η hadm F
  obtain ⟨-, -, hc, -⟩ := hstb S C W A
  obtain ⟨hM2n, -⟩ := hsc
  have hM2 : (2 : ℝ) ≤ (scaleM Λs n : ℝ) := by exact_mod_cast hM2n
  have hℓ := ellOf_gt_one n
  have hη := F.eta_pos
  have hτ : 0 < τ := by linarith
  have hα₁0 : 0 < α₁ := by linarith
  set P := F.Pret with hPdef
  have hroots := F.Pret_roots
  have hP0 : ∀ a ∈ P.roots, a ≠ 0 := fun a ha h ↦ by
    have := (hroots a ha).1; rw [h, norm_zero] at this; linarith [Real.exp_pos (-η)]
  -- the poles `b_j = 1/λ_j`
  obtain ⟨N, b, hsum, hcard, hmem, hbmem⟩ := enum_multiset (P.roots.map fun a ↦ a⁻¹)
  have hb0 : ∀ j, b j ≠ 0 := fun j ↦ by
    obtain ⟨a, ha, h⟩ := Multiset.mem_map.mp (hbmem j)
    rw [← h]; exact inv_ne_zero (hP0 a ha)
  have hlb : ∀ j, |Real.log ‖b j‖| ≤ τ / 4 := fun j ↦ by
    obtain ⟨a, ha, h⟩ := Multiset.mem_map.mp (hbmem j)
    rw [← h, norm_inv, Real.log_inv, abs_neg]
    exact (norm_bounds_drift (hroots a ha)).trans (by linarith)
  have hPdvd : P.roots ≤ C.Pc.roots := roots.le_of_dvd C.Pc_monic.ne_zero
    (Dvd.intro _ (monic_eq_rootPart_mul_rootCompl C.Pc_monic F.retained).symm)
  have hcount : ∀ x : ℂ, ‖x‖ = 1 → ∀ s : ℝ, 0 < s →
      ((Finset.univ.filter (fun j ↦ circDist (b j / ‖b j‖) x ≤ s)).card : ℝ) ≤
        Atheta Λs n * s + Btheta Λs n := by
    intro x hx s hs
    have h1 : (Finset.univ.filter (fun j ↦ circDist (b j / ‖b j‖) x ≤ s)).card =
        Multiset.card ((P.roots.map fun a ↦ a⁻¹).filter fun z ↦ circDist (z / ‖z‖) x ≤ s) := by
      convert hcard (fun z ↦ circDist (z / ‖z‖) x ≤ s) inferInstance
    rw [h1, Multiset.filter_map, Multiset.card_map]
    refine le_trans ?_ (hc x hx s hs.le).2
    exact_mod_cast Multiset.card_le_card (Multiset.filter_le_filter _ hPdvd)
  obtain ⟨⟨α, hαI, hray⟩, hcirc⟩ := hAR τ hτ (by linarith) N b hb0 hlb (Atheta Λs n)
    (Btheta Λs n) hcount α₁ hα₁0 (by linarith [Real.pi_gt_three])
  have hgsum : ∀ w : ℂ, (P.roots.map fun a ↦ greenTerm (Real.exp (2 * τ)) w a⁻¹).sum =
      ∑ j, greenTerm (Real.exp (2 * τ)) w (b j) := fun w ↦ by
    rw [hsum (fun z ↦ greenTerm (Real.exp (2 * τ)) w z), Multiset.map_map]; rfl
  -- no retained root of angle `α`
  have hangle : ∀ a ∈ P.roots, rootAngle a ≠ α := by
    intro a ha hang
    obtain ⟨j, hj⟩ := hmem a⁻¹ (Multiset.mem_map_of_mem _ ha)
    set ζ := rootZeta a⁻¹ with hζ
    have hrep : -Complex.exp (ζ.re + ζ.im * I) = a⁻¹ := by
      rw [Complex.re_add_im]; exact neg_exp_rootZeta (inv_ne_zero (hP0 a ha))
    have hre : |ζ.re| ≤ τ := by
      rw [← rootDrift_eq, rootDrift, norm_inv, Real.log_inv, abs_neg]
      exact (norm_bounds_drift (hroots a ha)).trans (by linarith)
    have him : |ζ.im| = α := by rw [← rootAngle_eq, rootAngle_inv, hang]
    obtain ⟨_, hav⟩ := hray ζ.re hre
    rcases abs_eq (by linarith [hαI.1] : 0 ≤ α) |>.mp him with h | h
    · exact (hav j).1 (by rw [hj, ← hrep, h])
    · exact (hav j).2 (by rw [hj, ← hrep, h]; push_cast; ring_nf)
  refine ⟨α, hαI, hangle, fun f hdeg ↦ ?_⟩
  have hαα₁ : α₁ ≤ α := hαI.1
  have hdeg' : (f.natDegree : ℝ) ≤ n * α ^ 2 / 2 := hdeg.trans (by
    have : α₁ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hα₁0.le hαα₁ 2
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith)
  have hcore := far_sector_core F.v_minimal hη h4η (by linarith) (by linarith [hαI.2]) hroots
    hangle hn0 (E₀ := Real.exp (hgtCE * scaleM Λs n * ellOf n))
    (Gm := CG * (Atheta Λs n * τ + Btheta Λs n))
    (fun w hw ↦ (hf τ h4η (by linarith) w hw).2)
    (fun w hw ↦ by rw [hgsum]; exact hcirc w hw)
    (fun ρ hρ ↦ by
      rw [hgsum, hgsum]
      exact (hray ρ hρ).1) f hdeg'
  unfold FilterData.vNear
  refine hcore.trans ?_
  have hcηM : 4 * cEta / (scaleM Λs n : ℝ) ≤ τ := by
    have := hadm.1
    rw [div_le_iff₀ (by linarith)] at this ⊢
    nlinarith
  have harith := far_const_arith hM2 hℓ.le hcη hcηM (by linarith) hCE.le hCG.le hCB.le
    (CA := standingConsts.CA)
  have hcos : 0 ≤ (2 * Real.cos (α / 2)) ^ n := by
    have : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,
      hαI.1], by linarith [Real.pi_gt_three, hαI.2]⟩
    positivity
  have hΓ : 0 ≤ polyDiskNorm (binTransform n f) (4 / 3 * n * α) := (norm_nonneg _).trans
    (norm_eval_le_polyDiskNorm (binTransform n f) (x := 0) (by
      rw [norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (by linarith [hαI.1])))
  rw [Real.exp_add]
  simp only [Atheta, Btheta] at harith ⊢
  calc (4 * π + 4 * τ) / (2 * π) * (Real.exp (hgtCE * ↑(scaleM Λs n) * ellOf n) *
        Real.exp (CG * (standingConsts.CA * ↑(scaleM Λs n) ^ 2 * ellOf n * τ +
          standingConsts.CB * ↑(scaleM Λs n) * ellOf n))) *
        (Real.exp (τ / 2) * polyDiskNorm (binTransform n f) (4 / 3 * ↑n * α) *
          (2 * Real.cos (α / 2)) ^ n * Real.exp (↑n * τ ^ 2 / 2))
      = ((4 * π + 4 * τ) / (2 * π) * (Real.exp (hgtCE * ↑(scaleM Λs n) * ellOf n) *
          Real.exp (CG * (standingConsts.CA * ↑(scaleM Λs n) ^ 2 * ellOf n * τ +
            standingConsts.CB * ↑(scaleM Λs n) * ellOf n))) * Real.exp (τ / 2)) *
          ((2 * Real.cos (α / 2)) ^ n * polyDiskNorm (binTransform n f) (4 / 3 * ↑n * α) *
            Real.exp (↑n * τ ^ 2 / 2)) := by ring
    _ ≤ Real.exp (((3 + hgtCE + CG * standingConsts.CB) / (4 * cEta) + CG * standingConsts.CA +
          1) * ↑(scaleM Λs n) ^ 2 * ellOf n * τ) *
          ((2 * Real.cos (α / 2)) ^ n * polyDiskNorm (binTransform n f) (4 / 3 * ↑n * α) *
            Real.exp (↑n * τ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right harith (by positivity)
    _ = _ := by ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.far_sector__sol := @SymBoolFunc.far_sector__sol
