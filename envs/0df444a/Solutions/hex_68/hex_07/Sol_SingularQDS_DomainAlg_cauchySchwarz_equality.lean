-- Prove2me | solution 1 for SingularQDS.DomainAlg.cauchySchwarz_equality
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:28:25.965419+00:00
-- url     : https://prove2.me/submissions/fdfeaec3-8fb5-4ef6-b460-9fc5eeab422c

import Mathlib
import Definitions.hex_5e.hex_01.Def_QAlgorithms_Papers_Independent_Renew46_P06

open QAlgorithms.Papers.Independent.Dependency50.P13 (State NuclearRepresentation operatorTrace)
open ContinuousLinearMap
open scoped ComplexConjugate ENNReal

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

private lemma summable_rankOne (u v : ℕ → H) (h : Summable (fun n => ‖u n‖ * ‖v n‖))
    (x : H) : Summable (fun n => inner ℂ (v n) x • u n) := by
  apply Summable.of_norm_bounded (h.mul_right ‖x‖)
  intro n
  rw [norm_smul]
  calc
    ‖inner ℂ (v n) x‖ * ‖u n‖ ≤ (‖v n‖ * ‖x‖) * ‖u n‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖u n‖ * ‖v n‖ * ‖x‖ := by ring

private lemma hasSum_nuclear_diagonal (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H)
    (u v : ℕ → H) (h : NuclearRepresentation T u v) :
    HasSum (fun i => inner ℂ (b i) (T (b i))) (∑' n, inner ℂ (v n) (u n)) := by
  let a (n : ℕ) (i : ι) := inner ℂ (v n) (b i) * inner ℂ (b i) (u n)
  have hp : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    norm_num
    exact Real.HolderConjugate.two_two
  have habs (n : ℕ) :
      (Summable (fun i => ‖a n i‖)) ∧ ∑' i, ‖a n i‖ ≤ ‖u n‖ * ‖v n‖ := by
    simpa [a, norm_mul, b.repr_apply_apply, mul_comm (‖u n‖),
      norm_inner_symm (𝕜 := ℂ) (v n)] using lp.tsum_mul_le_mul_norm hp (b.repr (v n)) (b.repr (u n))
  have ha : Summable (Function.uncurry a) := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨fun n => (habs n).1, ?_⟩
    exact h.1.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun n => (habs n).2)
  have row (i : ι) : (∑' n, a n i) = inner ℂ (b i) (T (b i)) := by
    simpa only [a, innerSL_apply_apply, inner_smul_right, ← h.2 (b i)] using
      ((summable_rankOne u v h.1 (b i)).hasSum.mapL (innerSL ℂ (b i))).tsum_eq
  have col (n : ℕ) : (∑' i, a n i) = inner ℂ (v n) (u n) :=
    b.tsum_inner_mul_inner _ _
  have hs : Summable (fun i => ∑' n, a n i) := ha.prod_symm.prod
  have hcomm : (∑' i, ∑' n, a n i) = ∑' n, ∑' i, a n i := ha.tsum_comm
  have hsum := hs.hasSum
  rw [hcomm] at hsum
  simpa only [row, col] using hsum

private lemma hasSum_nuclear_sandwich (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H)
    (u v : ℕ → H) (h : NuclearRepresentation T u v) (A B : H →L[ℂ] H) :
    HasSum (fun i => inner ℂ (b i) ((A * T * B) (b i)))
      (∑' n, inner ℂ (v n) ((B * A) (u n))) := by
  have hn : NuclearRepresentation (A * T * B) (fun n => A (u n)) (fun n => B.adjoint (v n)) := by
    refine ⟨?_, fun x => ?_⟩
    · refine (h.1.mul_left (‖A‖ * ‖B.adjoint‖)).of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      calc
        ‖A (u n)‖ * ‖B.adjoint (v n)‖ ≤ (‖A‖ * ‖u n‖) * (‖B.adjoint‖ * ‖v n‖) :=
          mul_le_mul (le_opNorm _ _) (le_opNorm _ _) (norm_nonneg _) (by positivity)
        _ = (‖A‖ * ‖B.adjoint‖) * (‖u n‖ * ‖v n‖) := by ring
    · rw [mul_apply_eq_comp, mul_apply_eq_comp, h.2 (B x)]
      simpa only [map_smul, adjoint_inner_left] using
        ((summable_rankOne u v h.1 (B x)).hasSum.mapL A).tsum_eq.symm
  simpa only [adjoint_inner_left, mul_apply_eq_comp] using
    hasSum_nuclear_diagonal b _ _ _ hn

private lemma state_secondMoment (b : HilbertBasis ι ℂ H) (Omega : State b) (Y : H →L[ℂ] H) :
    let m := operatorTrace b (Omega.val.val * (star Y * Y))
    m.im = 0 ∧ 0 ≤ m.re ∧ (m = 0 ↔ Y * Omega.val.val = 0) := by
  intro m
  let T := Omega.val.val
  obtain ⟨u, v, hn⟩ := Omega.val.property
  have hT : 0 ≤ T := (nonneg_iff_isPositive T).mpr <| (isPositive_def').mpr
    ⟨Omega.property.1.1, fun x => by
      rw [reApplyInnerSelf, inner_re_symm (𝕜 := ℂ)]
      exact Omega.property.1.2 x⟩
  let S := CFC.sqrt T
  have hs : star S = S := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).star_eq
  have hss : S * S = T := CFC.sqrt_mul_sqrt_self T hT
  let D := S * star Y
  have hfactor : Y * T * star Y = star D * D := by
    rw [show star D = Y * S by simp [D, hs], ← hss]
    simp only [D, mul_assoc]
  have hdiag (i : ι) : inner ℂ (b i) ((Y * T * star Y) (b i)) = (‖D (b i)‖ ^ 2 : ℝ) := by
    rw [hfactor, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  have hleft := hasSum_nuclear_sandwich b T u v hn 1 (star Y * Y)
  have hright := hasSum_nuclear_sandwich b T u v hn Y (star Y)
  have htrace : m = ∑' n, inner ℂ (v n) ((star Y * Y) (u n)) := by
    simpa only [m, operatorTrace, one_mul, mul_one] using hleft.tsum_eq
  rw [← htrace] at hright
  have hm : HasSum (fun i => (‖D (b i)‖ ^ 2 : ℝ)) m.re := by
    simpa only [Complex.reCLM_apply, hdiag, Complex.ofReal_re] using hright.mapL Complex.reCLM
  have hmComplex : m = (m.re : ℂ) := by
    have hcast : HasSum (fun i => ((‖D (b i)‖ ^ 2 : ℝ) : ℂ)) (m.re : ℂ) :=
      hm.mapL Complex.ofRealCLM
    exact (by simpa only [hdiag] using hright : HasSum _ m).unique hcast
  refine ⟨by rw [hmComplex, Complex.ofReal_im], hm.tsum_eq ▸ tsum_nonneg (fun _ => sq_nonneg _), ?_⟩
  constructor
  · intro heq
    have hzero (i : ι) : D (b i) = 0 := by
      have hle := hm.summable.le_tsum i (fun j _ => sq_nonneg ‖D (b j)‖)
      rw [hm.tsum_eq, heq, Complex.zero_re] at hle
      have : ‖D (b i)‖ = 0 := by nlinarith
      exact norm_eq_zero.mp this
    have hD : D = 0 := by
      ext x
      have h := (b.hasSum_repr x).mapL D
      simp only [map_smul, hzero, smul_zero] at h
      exact h.unique ((hasSum_zero : HasSum (fun _ : ι => (0 : H)) 0))
    have hYS : Y * S = 0 := by
      simpa [D, hs] using congrArg star hD
    change Y * T = 0
    rw [← hss, ← mul_assoc, hYS, zero_mul]
  · intro heq
    change Y * T = 0 at heq
    rw [heq, zero_mul] at hright
    exact hright.unique (by simpa only [zero_apply, inner_zero_right] using
      (hasSum_zero : HasSum (fun _ : ι => (0 : ℂ)) 0))

theorem solution (b : HilbertBasis ι ℂ H) (Omega : State b) (X : H →L[ℂ] H) :
    let c := operatorTrace b (Omega.val.val.comp X)
    let v := operatorTrace b (Omega.val.val.comp (X.adjoint.comp X))
    v.im = 0 ∧ Complex.normSq c ≤ v.re ∧
      (v = (Complex.normSq c : ℂ) ↔
        (X - c • ContinuousLinearMap.id ℂ H).comp Omega.val.val = 0) := by
  let T := Omega.val.val
  let φ (A : H →L[ℂ] H) := operatorTrace b (T * A)
  let c := φ X
  let Y := X - c • (1 : H →L[ℂ] H)
  change (φ (star X * X)).im = 0 ∧ Complex.normSq c ≤ (φ (star X * X)).re ∧
    (φ (star X * X) = (Complex.normSq c : ℂ) ↔ Y * T = 0)
  obtain ⟨u, v, hn⟩ := Omega.val.property
  have hφ (A : H →L[ℂ] H) : HasSum (fun i => inner ℂ (b i) ((T * A) (b i))) (φ A) := by
    have h := hasSum_nuclear_sandwich b T u v hn 1 A
    simpa only [φ, operatorTrace, one_mul] using h.summable.hasSum
  have hadd (A B : H →L[ℂ] H) : φ (A + B) = φ A + φ B :=
    (hφ _).unique (by simpa only [mul_apply_eq_comp, add_apply, map_add, inner_add_right] using
      ((hφ A).add (hφ B)))
  have hsub (A B : H →L[ℂ] H) : φ (A - B) = φ A - φ B :=
    (hφ _).unique (by simpa only [mul_apply_eq_comp, sub_apply, map_sub, inner_sub_right] using
      ((hφ A).sub (hφ B)))
  have hsmul (z : ℂ) (A : H →L[ℂ] H) : φ (z • A) = z * φ A :=
    (hφ _).unique (by simpa only [mul_apply_eq_comp, smul_apply, map_smul, inner_smul_right, smul_eq_mul] using
      ((hφ A).mul_left z))
  have hstar : φ (star X) = conj c := by
    have hleft := hasSum_nuclear_sandwich b T u v hn 1 (star X)
    have hright := hasSum_nuclear_sandwich b T u v hn (star X) 1
    have hT : T.adjoint = T := Omega.property.1.1
    have hdiag (i : ι) : inner ℂ (b i) ((star X * T) (b i)) =
        conj (inner ℂ (b i) ((T * X) (b i))) := by
      simp only [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
      calc
        inner ℂ (X (b i)) (T (b i)) = inner ℂ (T (X (b i))) (b i) := by
          rw [← T.adjoint_inner_right, hT]
        _ = conj (inner ℂ (b i) (T (X (b i)))) := (inner_conj_symm _ _).symm
    have h := hright.unique (by simpa only [mul_one, hdiag] using ((RCLike.hasSum_conj' ℂ).mpr (hφ X)))
    have hh : φ (star X) = ∑' n, inner ℂ (v n) ((star X) (u n)) := by
      simpa only [φ, operatorTrace, one_mul, mul_one] using hleft.tsum_eq
    exact hh.trans (by simpa only [one_mul] using h)
  have hunit : φ 1 = 1 := by simpa only [φ, mul_one] using Omega.property.2
  have hvar : φ (star Y * Y) = φ (star X * X) - (Complex.normSq c : ℂ) := by
    have he : star Y * Y = star X * X - c • star X - conj c • X + (conj c * c) • 1 := by
      simp only [Y, star_sub, star_smul, star_one, starRingEnd_apply, sub_mul, mul_sub,
        mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub, smul_smul, mul_comm c (star c)]
      abel
    rw [he, hadd, hsub, hsub, hsmul, hsmul, hsmul, hunit, hstar,
      show φ X = c from rfl, Complex.normSq_eq_conj_mul_self]
    ring
  obtain ⟨him, -, -⟩ := state_secondMoment b Omega X
  obtain ⟨-, hnonneg, heq⟩ := state_secondMoment b Omega Y
  change 0 ≤ (φ (star Y * Y)).re at hnonneg
  change φ (star Y * Y) = 0 ↔ Y * T = 0 at heq
  rw [hvar] at hnonneg heq
  rw [Complex.sub_re, Complex.ofReal_re, sub_nonneg] at hnonneg
  exact ⟨him, hnonneg, sub_eq_zero.symm.trans heq⟩
