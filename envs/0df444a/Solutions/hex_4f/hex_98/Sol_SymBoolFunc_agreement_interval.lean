-- Prove2me | solution 1 for SymBoolFunc.agreement_interval
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:48.71815+00:00
-- url     : https://prove2.me/submissions/efabd073-f6d9-4375-98fa-f2ed9e8c095a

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
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

namespace SymBoolFunc

open Polynomial

section Interpolation

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem natDegree_gridInterpolant_le (H : Fin (n + 1) → K) :
    (gridInterpolant H).natDegree ≤ n := by
  apply Polynomial.natDegree_le_of_degree_le
  simpa [gridInterpolant] using Lagrange.degree_interpolate_le (s := Finset.univ) H
    (grid_injective (K := K) (n := n)).injOn

end Interpolation

theorem degree_le {n : ℕ} (F : Profile n) : degree F ≤ n :=
  natDegree_gridInterpolant_le _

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

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

/-- The reflected profile `k ↦ F(n - k)`. -/
def Profile.reflect {n : ℕ} (F : Profile n) : Profile n := fun i ↦ F i.rev

theorem interpolant_reflect {n : ℕ} (F : Profile n) :
    interpolant F.reflect = (interpolant F).comp (C (n : ℚ) - X) := by
  symm
  apply eq_gridInterpolant
  · have hlin : (C (n : ℚ) - X).natDegree = 1 := by compute_degree!
    by_cases h0 : interpolant F = 0
    · rw [h0, zero_comp, degree_zero]; exact WithBot.bot_lt_coe _
    have hc : (interpolant F).comp (C (n : ℚ) - X) ≠ 0 := by
      intro h; apply h0
      have := congrArg natDegree h
      rw [natDegree_comp, hlin, mul_one, natDegree_zero] at this
      rw [eq_C_of_natDegree_eq_zero this] at h ⊢
      rw [C_comp] at h; exact h
    rw [degree_eq_natDegree hc, natDegree_comp, hlin, mul_one]
    exact_mod_cast Nat.lt_succ_of_le (degree_le F)
  · intro i
    rw [eval_comp, eval_sub, eval_C, eval_X]
    have := eval_interpolant F i.rev
    rw [Fin.val_rev, show n + 1 - (i.val + 1) = n - i.val by omega,
      Nat.cast_sub (by omega : i.val ≤ n)] at this
    exact this

theorem degree_reflect {n : ℕ} (F : Profile n) : degree F.reflect = degree F := by
  rw [degree, degree, interpolant_reflect, natDegree_comp]
  have hlin : (C (n : ℚ) - X).natDegree = 1 := by compute_degree!
  rw [hlin, mul_one]

theorem deficit_reflect {n : ℕ} (F : Profile n) : deficit F.reflect = deficit F := by
  rw [deficit, deficit, degree_reflect]

theorem nonconstant_reflect {n : ℕ} {F : Profile n} (hF : Nonconstant F) :
    Nonconstant F.reflect := by
  obtain ⟨i, j, h⟩ := hF
  exact ⟨i.rev, j.rev, by simpa [Profile.reflect] using h⟩

theorem signWord_reflect {n : ℕ} (F : Profile n) (k : ℤ) :
    signWord F.reflect k = signWord F (n - k) := by
  by_cases hk : 0 ≤ k ∧ k.toNat ≤ n
  · have hk' : 0 ≤ (n : ℤ) - k ∧ ((n : ℤ) - k).toNat ≤ n := ⟨by omega, by omega⟩
    simp only [signWord, hk, hk', and_self, dite_true, Profile.reflect]
    congr 3
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · have hk' : ¬ (0 ≤ (n : ℤ) - k ∧ ((n : ℤ) - k).toNat ≤ n) := by omega
    simp only [signWord, hk, hk', dite_false]

/-- The standing assumptions for the reflected profile. -/
def Standing.reflect (S : Standing Λs n) : Standing Λs n where
  F := S.F.reflect
  nonconstant := nonconstant_reflect S.nonconstant
  deficit_ge := by rw [deficit_reflect]; exact S.deficit_ge

theorem Standing.reflect_Z (S : Standing Λs n) (k : ℤ) : S.reflect.Z k = S.Z (n - k) := by
  simp only [Standing.Z, Standing.reflect, signWord_reflect]

/-- The central data of the reflected profile: `y` reflected, `P` replaced by its monic
reverse; the block is unchanged because it is centered. -/
noncomputable def CentralData.reflect {S : Standing Λs n} (C : CentralData S) :
    CentralData S.reflect where
  y k := C.y (n - k)
  P := monicReverse C.P
  minimal := C.minimal.reflect n
  degree_pos := by rw [natDegree_monicReverse C.minimal.coeff_zero_ne_zero]; exact C.degree_pos
  degree_le := by rw [natDegree_monicReverse C.minimal.coeff_zero_ne_zero]; exact C.degree_le
  start := C.start
  len := C.len
  centered := C.centered
  len_ge := C.len_ge
  agree := by
    intro k hk1 hk2
    have hc := C.centered
    have h := C.agree (n - k) (by omega) (by omega)
    rw [Standing.reflect_Z]
    rw [show ((n - k : ℕ) : ℤ) = (n : ℤ) - k by
      push_cast [Nat.cast_sub (show k ≤ n by omega)]; ring]
      at h
    simpa using h

theorem CentralData.reflect_yc {S : Standing Λs n} (C : CentralData S) (k : ℤ) :
    C.reflect.yc k = C.yc (n - k) := rfl

theorem CentralData.center_agree {S : Standing Λs n} (C : CentralData S) (hlen : 1 ≤ C.len)
    {k : ℕ} (hk : 2 * k = n) : C.yc k = S.Z k := by
  have hc := C.centered
  exact C.agree k (by omega) (by omega)

/-- Section 4.6: the agreement interval. Either `y = Z` on all of `0..n` (full agreement, with
the working block `t = 0`), or, after replacing the profile by `k ↦ F(n-k)` and `y` by
`k ↦ y_{n-k}` if needed, there is a first defect `t`: a working block satisfying (D). -/
theorem agreement_interval__sol :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S),
      (∃ W : WorkingBlock C, W.t = 0 ∧ ∀ k : ℕ, k ≤ n → C.yc k = S.Z k) ∨
      ∃ (S' : Standing Λs n) (C' : CentralData S') (W : WorkingBlock C'), W.HasDefect := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λs hΛ
  filter_upwards [eventually_scale_comparison hΛ, eventually_ge_atTop 2] with n hsc hn2
  obtain ⟨hM2, hM3R, _, hΛlo, _, hreq⟩ := hsc
  intro S C
  classical
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hM2R : (2 : ℝ) ≤ scaleM Λs n := by exact_mod_cast hM2
  have hR0 : 0 < scaleR Λs n := by
    have hℓ1 := ellOf_gt_one n
    have : scaleR Λs n = scaleLam Λs n * ellOf n := by
      rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp
    rw [this]; nlinarith
  have hu0pos : 0 < uZero Λs n := by unfold uZero cOne; positivity
  have hu0n : uZero Λs n ≤ (n : ℝ) - 1 := by
    unfold uZero
    have hc1 : cOne ≤ 1 / 4 := by
      unfold cOne
      have := Real.exp_le_one_iff.mpr (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      linarith
    have h1 : (scaleM Λs n : ℝ) ^ 2 * scaleR Λs n ≤ n / 2 := by
      have : (scaleM Λs n : ℝ) ^ 2 * scaleR Λs n * 2 ≤ (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n := by
        have := mul_le_mul_of_nonneg_left hM2R
          (by positivity : (0 : ℝ) ≤ (scaleM Λs n : ℝ) ^ 2 * scaleR Λs n)
        nlinarith
      linarith
    have h2 : cOne * (scaleM Λs n : ℝ) ^ 2 * scaleR Λs n ≤ 1 / 4 * (n / 2) := by
      rw [mul_assoc]
      exact mul_le_mul hc1 h1 (by positivity) (by norm_num)
    linarith
  have hlen1 : 1 ≤ C.len := by
    have := C.len_ge; have : (0 : ℝ) < C.len := by linarith
    exact_mod_cast this
  have hcent := C.centered
  -- the candidate first defects
  let T : Finset ℕ := (Finset.range n).filter
    (fun t ↦ 2 * t < n ∧ (C.yc t ≠ S.Z t ∨ C.yc ((n : ℤ) - t) ≠ S.Z ((n : ℤ) - t)))
  by_cases hT : T = ∅
  · -- full agreement
    left
    have hfull : ∀ k : ℕ, k ≤ n → C.yc k = S.Z k := by
      intro k hk
      by_contra hne
      rcases lt_trichotomy (2 * k) n with h | h | h
      · have : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h, Or.inl hne⟩
        rw [hT] at this; simp at this
      · exact hne (C.center_agree hlen1 h)
      · have : n - k ∈ T := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, Or.inr ?_⟩
          rw [show (n : ℤ) - ((n - k : ℕ) : ℤ) = k by push_cast [Nat.cast_sub hk]; ring]
          exact hne
        rw [hT] at this; simp at this
    refine ⟨⟨0, by omega, fun k hk1 hk2 ↦ ?_, ?_⟩, rfl, hfull⟩
    · have := hfull k.toNat (by omega)
      rwa [show ((k.toNat : ℕ) : ℤ) = k by omega] at this
    · simpa using hu0n
  · -- a first defect
    right
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
    set t := T.max' hTne with ht
    have htT : t ∈ T := T.max'_mem hTne
    obtain ⟨_, ht2, hdef⟩ := Finset.mem_filter.mp htT
    have hmax : ∀ s ∈ T, s ≤ t := fun s hs ↦ T.le_max' s hs
    have hI : ∀ k : ℤ, (t : ℤ) < k → k < (n : ℤ) - t → C.yc k = S.Z k := by
      intro k hk1 hk2
      by_contra hne
      have hk0 : 0 ≤ k := by omega
      set m := k.toNat with hm
      have hmk : (m : ℤ) = k := by omega
      rcases lt_trichotomy (2 * m) n with h | h | h
      · have : m ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h,
          Or.inl (by rw [hmk]; exact hne)⟩
        have := hmax m this; omega
      · exact hne (by rw [← hmk]; exact C.center_agree hlen1 h)
      · have : n - m ∈ T := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, Or.inr ?_⟩
          rw [show (n : ℤ) - ((n - m : ℕ) : ℤ) = k by
            push_cast [Nat.cast_sub (by omega : m ≤ n)]; omega]
          exact hne
        have := hmax (n - m) this; omega
    have hstart : t + 1 ≤ C.start := by
      by_contra hlt
      push Not at hlt
      rcases hdef with h | h
      · exact h (C.agree t (by omega) (by omega))
      · apply h
        have := C.agree (n - t) (by omega) (by omega)
        rwa [show ((n - t : ℕ) : ℤ) = (n : ℤ) - t by
          push_cast [Nat.cast_sub (by omega : t ≤ n)]; ring]
          at this
    have hlong : uZero Λs n ≤ ((n - 2 * t : ℕ) : ℝ) - 1 := by
      have hl := C.len_ge
      have : (C.len : ℝ) ≤ ((n - 2 * t : ℕ) : ℝ) - 1 := by
        have : C.len + 1 ≤ n - 2 * t := by omega
        have h' : ((C.len + 1 : ℕ) : ℝ) ≤ ((n - 2 * t : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h'; linarith
      linarith
    rcases hdef with h | h
    · exact ⟨S, C, ⟨t, ht2, hI, hlong⟩, h⟩
    · refine ⟨S.reflect, C.reflect, ⟨t, ht2, fun k hk1 hk2 ↦ ?_, hlong⟩, ?_⟩
      · rw [C.reflect_yc, S.reflect_Z]
        exact hI _ (by omega) (by omega)
      · change C.reflect.yc t ≠ S.reflect.Z t
        rw [C.reflect_yc, S.reflect_Z]; exact h

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.agreement_interval__sol := @SymBoolFunc.agreement_interval__sol
