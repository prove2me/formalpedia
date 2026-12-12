-- Prove2me | solution 1 for SymBoolFunc.standing_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:54:34.805006+00:00
-- url     : https://prove2.me/submissions/3557ef36-a057-405c-8851-bb4f2694ec66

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
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Theorems.hex_93.hex_49.Thm_SymBoolFunc_angular_count
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
import Theorems.hex_67.hex_67.Thm_SymBoolFunc_projected_annihilator
import Theorems.hex_f3.hex_b9.Thm_SymBoolFunc_standing_scalar_bounds
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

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

open Polynomial Finset

theorem coeffL1Norm_pos {P : ℂ[X]} (hP : P ≠ 0) : 0 < coeffL1Norm P := by
  have hn : P.coeff P.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP
  apply sum_pos' (fun _ _ ↦ norm_nonneg _)
  exact ⟨P.natDegree, mem_support_iff.mpr hn, norm_pos_iff.mpr hn⟩

/-- Unit-circle evaluations cost no more than the coefficient norm. -/
theorem norm_eval_le_coeffL1Norm (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖P.eval z‖ ≤ coeffL1Norm P := by
  rw [eval_eq_sum]
  calc
    _ ≤ ∑ j ∈ P.support, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, norm_pow, hz, one_pow, mul_one]; rfl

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

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

theorem totalDrift_nonneg (P : ℂ[X]) : 0 ≤ totalDrift P :=
  Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem norm_circProj {a : ℂ} (ha : a ≠ 0) : ‖circProj a‖ = 1 := by
  simp [circProj, ha]

/-- The count of Lemma `lem:angular-count` for projections of the roots of a divisor `P` of
`A`, via the projected annihilator. -/
theorem projected_root_count :
    ∃ Cang : ℝ, 0 < Cang ∧ ∀ (m : ℕ) (h : ℝ) (Ac Pc : ℂ[X]), 1 ≤ m → 1 ≤ h → Pc.Monic →
      Pc.eval 0 ≠ 0 → Pc ∣ Ac → Ac.natDegree < m → 1 ≤ ‖Ac.eval 0‖ →
      (∀ z : ℂ, ‖z‖ = 1 → Real.exp (totalDrift Pc) * ‖Ac.eval z‖ ≤ Real.exp h) →
      ∀ x : ℂ, ‖x‖ = 1 → ∀ s : ℝ, 0 ≤ s →
        ((Pc.roots.filter (fun a ↦ circDist (circProj a) x ≤ s)).card : ℝ) ≤
          Cang * (m * s + Real.sqrt (m * h)) := by
  classical
  obtain ⟨Cang, hC, hcount⟩ := angular_count
  refine ⟨Cang, hC, ?_⟩
  intro m h Ac Pc hm hh hPc h0 hdvd hdeg hA0 hB x hx s hs
  have hAc : Ac ≠ 0 := by rintro rfl; simp at hA0; linarith
  obtain ⟨Ao, hdeg', hev, hbd, hle⟩ := projected_annihilator Ac Pc hPc h0 hdvd hAc
  have hroots0 : ∀ a ∈ Pc.roots, a ≠ 0 := by
    intro a ha h; rw [h] at ha; exact h0 ((mem_roots hPc.ne_zero).mp ha)
  have key := hcount m h Ao hm hh (by rw [hdeg']; exact hdeg) (by rw [hev]; exact hA0)
    (fun z hz ↦ (hbd z hz).trans (hB z hz)) x hx s hs
  refine le_trans ?_ key
  have e1 : (Pc.roots.filter (fun a ↦ circDist (circProj a) x ≤ s)).card =
      ((Pc.roots.map circProj).filter (fun z ↦ ‖z‖ = 1 ∧ circDist z x ≤ s)).card := by
    rw [Multiset.filter_map, Multiset.card_map]
    congr 1
    apply Multiset.filter_congr
    intro a ha
    simp [Function.comp, norm_circProj (hroots0 a ha)]
  rw [e1]
  exact_mod_cast Multiset.card_le_card (Multiset.filter_le_filter _ hle)

theorem circDist_conj (w x : ℂ) :
    circDist ((starRingEnd ℂ) w) x = circDist w ((starRingEnd ℂ) x) := by
  unfold circDist
  have : (starRingEnd ℂ) w / x = (starRingEnd ℂ) (w / (starRingEnd ℂ) x) := by
    rw [map_div₀, Complex.conj_conj]
  rw [this, Complex.arg_conj]
  split_ifs with h
  · rw [h]
  · rw [abs_neg]

theorem circProj_inv {a : ℂ} (ha : a ≠ 0) : circProj a⁻¹ = (starRingEnd ℂ) (circProj a) := by
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
  rw [circProj, circProj, map_div₀, Complex.conj_ofReal, norm_inv, Complex.inv_def,
    Complex.normSq_eq_norm_sq]
  push_cast
  field_simp

theorem abs_arg_exp_mul_I_le (θ : ℝ) : |Complex.arg (Complex.exp (θ * Complex.I))| ≤ |θ| := by
  by_cases h1 : -π < θ ∧ θ ≤ π
  · rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).mpr ⟨h1.1, by linarith [h1.2]⟩]
  · refine (Complex.abs_arg_le_pi _).trans ?_
    rcases not_and_or.mp h1 with h | h
    · rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith
    · rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith

/-- A root with angle in `[a₁, a₂]` projects into one of the two arcs of radius `(a₂-a₁)/2`
centred at `-e^{±i(a₁+a₂)/2}`. -/
theorem circDist_of_rootAngle_mem {a : ℂ} {a₁ a₂ : ℝ} (h1 : a₁ ≤ rootAngle a)
    (h2 : rootAngle a ≤ a₂) :
    circDist (circProj a) (-Complex.exp (((a₁ + a₂) / 2 : ℝ) * Complex.I)) ≤ (a₂ - a₁) / 2 ∨
      circDist (circProj a) (-Complex.exp ((-((a₁ + a₂) / 2) : ℝ) * Complex.I)) ≤
        (a₂ - a₁) / 2 := by
  have hs : 0 ≤ (a₂ - a₁) / 2 := by linarith
  by_cases ha : a = 0
  · left; simpa [circDist, circProj, ha] using hs
  set θ := Complex.arg (-a) with hθ
  have hproj : circProj a = -Complex.exp (θ * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (-a)
    rw [norm_neg, ← hθ] at h
    have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
    rw [circProj, div_eq_iff hn]; linear_combination h
  have hang : rootAngle a = |θ| := rfl
  rw [hang] at h1 h2
  rcases le_total 0 θ with hθ0 | hθ0
  · left
    rw [abs_of_nonneg hθ0] at h1 h2
    unfold circDist
    rw [hproj, neg_div_neg_eq, ← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub]
    refine (abs_arg_exp_mul_I_le _).trans ?_
    rw [abs_le]; constructor <;> linarith
  · right
    rw [abs_of_nonpos hθ0] at h1 h2
    unfold circDist
    rw [hproj, neg_div_neg_eq, ← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub]
    refine (abs_arg_exp_mul_I_le _).trans ?_
    rw [abs_le]; constructor <;> linarith

theorem card_filter_or_le {α : Type*} (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (s : Multiset α) :
    (s.filter fun a ↦ p a ∨ q a).card ≤ (s.filter p).card + (s.filter q).card := by
  have := congrArg Multiset.card (Multiset.filter_add_filter p q s)
  simp only [Multiset.card_add] at this
  omega

theorem ShortAnnihilator.dvd_complex {C : CentralData S} (A : ShortAnnihilator C) :
    C.Pc ∣ A.Ac := by
  have := Polynomial.map_dvd (algebraMap ℚ ℂ) A.dvd
  rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
    from RingHom.ext_int _ _] at this

theorem ShortAnnihilator.natDegree_Ac {C : CentralData S} (A : ShortAnnihilator C) :
    A.Ac.natDegree = A.A.natDegree :=
  natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) _

theorem ShortAnnihilator.one_le_norm_eval_zero {C : CentralData S} (A : ShortAnnihilator C) :
    1 ≤ ‖A.Ac.eval 0‖ := by
  rw [← coeff_zero_eq_eval_zero, ShortAnnihilator.Ac, coeff_map, eq_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs A.coeff_zero_ne

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem CentralData.Pc_eval_zero_ne (C : CentralData S) : C.Pc.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact C.minimal_complex.coeff_zero_ne_zero

/-- The final arithmetic of Proposition `prop:standing-bounds`(c). -/
theorem count_bound_conv {Cang CDeg Ch M ℓ d h s : ℝ} (hC : 0 < Cang) (hCD : 0 ≤ CDeg)
    (_hCh : 0 ≤ Ch + 1) (hM : 0 ≤ M) (hℓ : 0 ≤ ℓ) (_hd : 0 ≤ d) (hdle : d ≤ CDeg * M ^ 2 * ℓ)
    (hh0 : 0 ≤ h) (hhle : h ≤ (Ch + 1) * ℓ) (hs : 0 ≤ s) :
    Cang * (2 * d * s + Real.sqrt (2 * d * h)) ≤
      2 * Cang * CDeg * M ^ 2 * ℓ * s + Cang * Real.sqrt (2 * CDeg * (Ch + 1)) * M * ℓ := by
  have hsq : Real.sqrt (2 * d * h) ≤ M * ℓ * Real.sqrt (2 * CDeg * (Ch + 1)) := by
    rw [show M * ℓ * Real.sqrt (2 * CDeg * (Ch + 1)) =
        Real.sqrt ((M * ℓ) ^ 2 * (2 * CDeg * (Ch + 1))) by
      rw [Real.sqrt_mul (x := (M * ℓ) ^ 2) (by positivity), Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    calc 2 * d * h = 2 * (d * h) := by ring
      _ ≤ 2 * ((CDeg * M ^ 2 * ℓ) * ((Ch + 1) * ℓ)) := by
          gcongr
      _ = (M * ℓ) ^ 2 * (2 * CDeg * (Ch + 1)) := by ring
  have h2 : 2 * d * s ≤ 2 * CDeg * M ^ 2 * ℓ * s := by
    have := mul_le_mul_of_nonneg_right hdle hs
    linarith
  calc Cang * (2 * d * s + Real.sqrt (2 * d * h)) ≤
        Cang * (2 * CDeg * M ^ 2 * ℓ * s + M * ℓ * Real.sqrt (2 * CDeg * (Ch + 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add h2 hsq) hC.le
    _ = _ := by ring

/-- The constant of `projected_root_count`, fixed once. -/
noncomputable def projConst : ℝ :=
  @Classical.epsilon ℝ ⟨0⟩ fun Cang : ℝ =>
    0 < Cang ∧ ∀ (m : ℕ) (h : ℝ) (Ac Pc : ℂ[X]), 1 ≤ m → 1 ≤ h → Pc.Monic →
      Pc.eval 0 ≠ 0 → Pc ∣ Ac → Ac.natDegree < m → 1 ≤ ‖Ac.eval 0‖ →
      (∀ z : ℂ, ‖z‖ = 1 → Real.exp (totalDrift Pc) * ‖Ac.eval z‖ ≤ Real.exp h) →
      ∀ x : ℂ, ‖x‖ = 1 → ∀ s : ℝ, 0 ≤ s →
        ((Pc.roots.filter (fun a ↦ circDist (circProj a) x ≤ s)).card : ℝ) ≤
          Cang * (m * s + Real.sqrt (m * h))

theorem projConst_pos : 0 < projConst := (Classical.epsilon_spec projected_root_count).1

theorem projConst_spec (m : ℕ) (h : ℝ) (Ac Pc : ℂ[X]) (hm : 1 ≤ m) (hh : 1 ≤ h)
    (hPc : Pc.Monic) (h0 : Pc.eval 0 ≠ 0) (hdvd : Pc ∣ Ac) (hdeg : Ac.natDegree < m)
    (hA0 : 1 ≤ ‖Ac.eval 0‖)
    (hB : ∀ z : ℂ, ‖z‖ = 1 → Real.exp (totalDrift Pc) * ‖Ac.eval z‖ ≤ Real.exp h)
    (x : ℂ) (hx : ‖x‖ = 1) (s : ℝ) (hs : 0 ≤ s) :
    ((Pc.roots.filter (fun a ↦ circDist (circProj a) x ≤ s)).card : ℝ) ≤
      projConst * (m * s + Real.sqrt (m * h)) :=
  (Classical.epsilon_spec projected_root_count).2 m h Ac Pc hm hh hPc h0 hdvd hdeg hA0 hB x hx s hs

/-- `C_h = 3 + 2L`. -/
noncomputable def sbCh : ℝ := 3 + 2 * sbLg

theorem three_le_sbLg : 3 ≤ sbLg := by
  have := Real.log_nonneg one_le_CDeg; unfold sbLg; linarith

/-- `log d ≤ L ℓ` and `max(1, log 8d²) ≤ C_h ℓ`. -/
theorem log_degree_bound (C : CentralData S) (hM2 : 2 ≤ scaleM Λs n)
    (h1 : (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ≤ n) (hΛ1 : 1 ≤ scaleLam Λs n) :
    Real.log C.d ≤ sbLg * ellOf n ∧ max 1 (Real.log (8 * (C.d : ℝ) ^ 2)) ≤ sbCh * ellOf n := by
  have hCD := one_le_CDeg
  have hlogCD : 0 ≤ Real.log CDeg := Real.log_nonneg hCD
  have hℓ1 : 1 < ellOf n := ellOf_gt_one n
  have hM2R : (2 : ℝ) ≤ scaleM Λs n := by exact_mod_cast hM2
  have hR : scaleR Λs n = scaleLam Λs n * ellOf n := by
    rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp
  have hd1 : (1 : ℝ) ≤ C.d := by exact_mod_cast C.degree_pos
  have hdle : (C.d : ℝ) ≤ CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n := C.degree_le
  have hRge : 1 ≤ scaleR Λs n := by rw [hR]; nlinarith
  have hMn : (scaleM Λs n : ℝ) ≤ n := by
    have h3 : (scaleM Λs n : ℝ) ≤ (scaleM Λs n : ℝ) ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_left hRge (by positivity : (0 : ℝ) ≤ (scaleM Λs n : ℝ) ^ 3)
    linarith
  have hlogM : Real.log (scaleM Λs n) ≤ ellOf n := by
    rw [ellOf]; exact Real.log_le_log (by linarith) (by linarith)
  have hlogℓ : Real.log (ellOf n) ≤ ellOf n :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogd : Real.log C.d ≤ sbLg * ellOf n := by
    have hpos : 0 < CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n := by positivity
    have hc : Real.log CDeg ≤ Real.log CDeg * ellOf n := by nlinarith
    calc Real.log C.d ≤ Real.log (CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n) :=
          Real.log_le_log (by linarith) hdle
      _ = Real.log CDeg + 2 * Real.log (scaleM Λs n) + Real.log (ellOf n) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ Real.log CDeg * ellOf n + 3 * ellOf n := by linarith
      _ = sbLg * ellOf n := by rw [sbLg]; ring
  have hlog8 : Real.log 8 < 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hLg := three_le_sbLg
  refine ⟨hlogd, max_le ?_ ?_⟩
  · rw [sbCh]; nlinarith
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, sbCh]
    push_cast
    have : 3 ≤ 3 * ellOf n := by linarith
    linarith

/-- Part (c) of Proposition `prop:standing-bounds` at one point. -/
theorem standing_point_count (C : CentralData S) (A : ShortAnnihilator C)
    (hlog : max 1 (Real.log (8 * (C.d : ℝ) ^ 2)) ≤ sbCh * ellOf n)
    (hT : totalDrift C.Pc ≤ ellOf n) (hM : 0 < (scaleM Λs n : ℝ)) (x : ℂ) (hx : ‖x‖ = 1)
    (s : ℝ) (hs : 0 ≤ s) :
    ((C.Pc.roots.filter (fun a ↦ circDist (circProj a) x ≤ s)).card : ℝ) ≤
      2 * projConst * CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n * s +
        projConst * Real.sqrt (2 * CDeg * (sbCh + 1)) * scaleM Λs n * ellOf n := by
  have hℓ1 : 1 < ellOf n := ellOf_gt_one n
  have hd1 : (1 : ℝ) ≤ C.d := by exact_mod_cast C.degree_pos
  have hT0 := totalDrift_nonneg C.Pc
  have hLg := three_le_sbLg
  set h := max 1 (Real.log (8 * (C.d : ℝ) ^ 2)) + totalDrift C.Pc with hh
  have hh1 : 1 ≤ h := by have := le_max_left 1 (Real.log (8 * (C.d : ℝ) ^ 2)); linarith
  have hhle : h ≤ (sbCh + 1) * ellOf n := by linarith
  have hB : ∀ z : ℂ, ‖z‖ = 1 → Real.exp (totalDrift C.Pc) * ‖A.Ac.eval z‖ ≤ Real.exp h := by
    intro z hz
    have hz1 : ‖A.Ac.eval z‖ ≤ 8 * (C.d : ℝ) ^ 2 :=
      (norm_eval_le_coeffL1Norm _ hz).trans A.norm_le
    rw [hh, Real.exp_add, mul_comm]
    gcongr
    calc ‖A.Ac.eval z‖ ≤ 8 * (C.d : ℝ) ^ 2 := hz1
      _ = Real.exp (Real.log (8 * (C.d : ℝ) ^ 2)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_max_right _ _)
  have hdeg : A.Ac.natDegree < 2 * C.d := by rw [A.natDegree_Ac]; exact A.natDegree_lt
  have hm1 : 1 ≤ 2 * C.d := by have := C.degree_pos; unfold CentralData.d; omega
  refine (projConst_spec (2 * C.d) h A.Ac C.Pc hm1 hh1 C.Pc_monic C.Pc_eval_zero_ne
    A.dvd_complex hdeg A.one_le_norm_eval_zero hB x hx s hs).trans ?_
  rw [show ((2 * C.d : ℕ) : ℝ) = 2 * (C.d : ℝ) by push_cast; ring]
  refine (count_bound_conv projConst_pos (by linarith [one_le_CDeg]) (by unfold sbCh; linarith)
    hM.le (by linarith) (by linarith) C.degree_le (by linarith) hhle hs).trans (le_of_eq ?_)
  ring

/-- Proposition `prop:standing-bounds`. Part (c) is stated for the full multiset of roots
(and of their reciprocals); it then holds for every submultiset. -/
theorem standing_bounds__sol : ∃ K : StandingConsts, StandingBoundsHold K := by
  classical
  have hCD := one_le_CDeg
  have hc1 : 0 < cOne := by unfold cOne; positivity
  have hLg := three_le_sbLg
  have hCTpos : 0 < sbCT := by unfold sbCT; positivity
  refine ⟨⟨sbCT, 2 * projConst * CDeg, projConst * Real.sqrt (2 * CDeg * (sbCh + 1)), sbCh,
    hCTpos, by have := projConst_pos; positivity,
    by have := projConst_pos; have : 0 < sbCh := by unfold sbCh; linarith
       positivity, by unfold sbCh; linarith⟩, ?_⟩
  unfold StandingBoundsHold
  filter_upwards [eventually_ge_atTop (max 1 (max (8 * CDeg / cOne) (sbCT / cOne)))] with Λs hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛ2 : 8 * CDeg / cOne ≤ Λs := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hΛ
  have hΛ3 : sbCT / cOne ≤ Λs := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hΛ
  filter_upwards [eventually_scale_comparison hΛ1] with n hsc
  obtain ⟨hM2, h1, -, hΛlo, -, -⟩ := hsc
  intro S C W A
  have hM2R : (2 : ℝ) ≤ scaleM Λs n := by exact_mod_cast hM2
  have hΛc8 : 8 * CDeg ≤ cOne * scaleLam Λs n := by
    rw [div_le_iff₀ hc1] at hΛ2; nlinarith
  have hΛcT : sbCT ≤ cOne * scaleLam Λs n := by
    rw [div_le_iff₀ hc1] at hΛ3; nlinarith
  have hΛ1' : 1 ≤ scaleLam Λs n := by linarith
  obtain ⟨-, hmax8d⟩ := log_degree_bound C hM2 h1 hΛ1'
  obtain ⟨h2d, hJ, hu4, hb1, hb2⟩ := standing_scalar_bounds C W hM2 h1 hΛ1' hΛc8 hΛcT
  have hAc0 : A.Ac ≠ 0 := by
    intro h; have := A.one_le_norm_eval_zero; rw [h] at this; simp at this; linarith
  have hlogA : max 1 (Real.log (coeffL1Norm A.Ac)) ≤ sbCh * ellOf n := by
    refine le_trans (max_le_max le_rfl ?_) hmax8d
    exact Real.log_le_log (coeffL1Norm_pos hAc0) A.norm_le
  have hT : totalDrift C.Pc ≤ ellOf n := hb1.trans hb2
  have hcnt := standing_point_count C A hmax8d hT (by linarith)
  refine ⟨⟨C.degree_le, A.natDegree_lt, h2d, hJ, hu4, hlogA⟩, ⟨hb1, hb2⟩, ?_, ?_⟩
  · intro x hx s hs
    refine ⟨(hcnt x hx s hs).trans (le_of_eq (by ring)), ?_⟩
    have hx' : ‖(starRingEnd ℂ) x‖ = 1 := by rw [Complex.norm_conj]; exact hx
    have e : (C.Pc.roots.filter (fun a ↦ circDist (a⁻¹ / ‖a⁻¹‖) x ≤ s)) =
        (C.Pc.roots.filter (fun a ↦ circDist (circProj a) ((starRingEnd ℂ) x) ≤ s)) := by
      apply Multiset.filter_congr
      intro a ha
      have ha0 : a ≠ 0 := by
        intro h0; rw [h0] at ha
        exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp ha)
      change circDist (circProj a⁻¹) x ≤ s ↔ _
      rw [circProj_inv ha0, circDist_conj]
    rw [e]
    exact (hcnt _ hx' s hs).trans (le_of_eq (by ring))
  · intro a₁ a₂ ha
    set c := (a₁ + a₂) / 2
    set s := (a₂ - a₁) / 2 with hs
    have hs0 : 0 ≤ s := by linarith
    set x₁ := -Complex.exp ((c : ℝ) * Complex.I)
    set x₂ := -Complex.exp ((-c : ℝ) * Complex.I)
    have hx₁ : ‖x₁‖ = 1 := by rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
    have hx₂ : ‖x₂‖ = 1 := by rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
    have hle : (C.Pc.roots.filter (fun a ↦ a₁ ≤ rootAngle a ∧ rootAngle a ≤ a₂)).card ≤
        (C.Pc.roots.filter (fun a ↦ circDist (circProj a) x₁ ≤ s)).card +
          (C.Pc.roots.filter (fun a ↦ circDist (circProj a) x₂ ≤ s)).card := by
      refine le_trans (Multiset.card_le_card (Multiset.monotone_filter_right _ ?_))
        (card_filter_or_le _ _ _)
      intro a ⟨h1, h2⟩
      exact circDist_of_rootAngle_mem h1 h2
    have e1 := hcnt x₁ hx₁ s hs0
    have e2 := hcnt x₂ hx₂ s hs0
    have : ((C.Pc.roots.filter (fun a ↦ a₁ ≤ rootAngle a ∧ rootAngle a ≤ a₂)).card : ℝ) ≤
        (C.Pc.roots.filter (fun a ↦ circDist (circProj a) x₁ ≤ s)).card +
          (C.Pc.roots.filter (fun a ↦ circDist (circProj a) x₂ ≤ s)).card := by
      exact_mod_cast hle
    have hs2 : a₂ - a₁ = 2 * s := by rw [hs]; ring
    rw [hs2]; nlinarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.standing_bounds__sol := @SymBoolFunc.standing_bounds__sol
