-- Prove2me | solution 1 for ChanTomoPT.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:35:58.396832+00:00
-- url     : https://prove2.me/submissions/cf60b974-637f-4026-ab3c-f3ec4ef8b95f

import Mathlib
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_8c.hex_4f.Def_ChanTomoPT_matrixNorms
import Theorems.hex_09.hex_61.Thm_TraceNormSeminorm_traceNorm_add_le
import Theorems.hex_1a.hex_0c.Thm_TraceNormSeminorm_traceNorm_smul

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Matrix MeasureTheory
open scoped ComplexOrder

open ChanTomoPT

namespace CT73

open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

lemma tn_eq (M : Matrix n n ℂ) : WildeQIT.traceNorm M = QAlgorithms.traceNorm M := by
  unfold WildeQIT.traceNorm QAlgorithms.traceNorm
  have h0 : 0 ≤ Mᴴ * M := (posSemidef_conjTranspose_mul_self M).nonneg
  rw [CFC.sqrt_eq_real_sqrt (Mᴴ * M) h0, cfcₙ_eq_cfc (hf0 := by simp)]

lemma tn_add (M N : Matrix n n ℂ) :
    WildeQIT.traceNorm (M + N) ≤ WildeQIT.traceNorm M + WildeQIT.traceNorm N := by
  rw [tn_eq, tn_eq, tn_eq]; exact TraceNormSeminorm.traceNorm_add_le M N

lemma tn_neg (M : Matrix n n ℂ) : WildeQIT.traceNorm (-M) = WildeQIT.traceNorm M := by
  rw [tn_eq, tn_eq, show -M = (-1 : ℂ) • M by simp, TraceNormSeminorm.traceNorm_smul]
  simp

lemma tn_sub_abs (M N : Matrix n n ℂ) :
    |WildeQIT.traceNorm M - WildeQIT.traceNorm N| ≤ WildeQIT.traceNorm (M - N) := by
  have h1 := tn_add (M - N) N
  have h2 := tn_add (N - M) M
  rw [sub_add_cancel] at h1
  rw [sub_add_cancel] at h2
  have h3 : WildeQIT.traceNorm (N - M) = WildeQIT.traceNorm (M - N) := by
    rw [← tn_neg (M - N), neg_sub]
  rw [abs_le]; constructor <;> linarith

lemma tn_sum {K : Type} (s : Finset K) (f : K → Matrix n n ℂ) :
    WildeQIT.traceNorm (∑ c ∈ s, f c) ≤ ∑ c ∈ s, WildeQIT.traceNorm (f c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [tn_eq]
    unfold QAlgorithms.traceNorm
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (tn_add _ _).trans (by linarith)

/-- Euclidean norm of a vector -/
noncomputable def nrm (v : n → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

lemma dot_self (v : n → ℂ) : star v ⬝ᵥ v = ((nrm v ^ 2 : ℝ) : ℂ) := by
  unfold nrm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp only [dotProduct, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.mul_conj', mul_comm]
  rfl

lemma tn_rank_one (x y : n → ℂ) :
    WildeQIT.traceNorm (vecMulVec x (star y)) ≤ nrm x * nrm y := by
  have hx0 : 0 ≤ nrm x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ nrm y := Real.sqrt_nonneg _
  set M := vecMulVec x (star y) with hM
  have hMM : Mᴴ * M = ((nrm x ^ 2 : ℝ) : ℂ) • vecMulVec y (star y) := by
    rw [hM, conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec, dot_self, vecMulVec_smul]
  by_cases hy : nrm y = 0
  · have hMM0 : Mᴴ * M = 0 := by
      have : star y ⬝ᵥ y = 0 := by rw [dot_self, hy]; simp
      rw [hM, conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec]
      have hy' : ∀ i, y i = 0 := by
        intro i
        unfold nrm at hy
        rw [Real.sqrt_eq_zero (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at hy
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖y i‖)).mp hy i (Finset.mem_univ _)
        simpa using this
      have : y = 0 := funext hy'
      subst this
      simp
    unfold WildeQIT.traceNorm
    rw [hMM0, CFC.sqrt_zero]
    simp only [trace_zero, Complex.zero_re]
    positivity
  · have hyp : 0 < nrm y := lt_of_le_of_ne hy0 (Ne.symm hy)
    set B : Matrix n n ℂ := ((nrm x / nrm y : ℝ) : ℂ) • vecMulVec y (star y) with hB
    have hB0 : 0 ≤ B := by
      rw [hB]
      apply PosSemidef.nonneg
      exact (posSemidef_vecMulVec_self_star y).smul (Complex.zero_le_real.mpr (by positivity))
    have hBB : B * B = Mᴴ * M := by
      rw [hMM, hB, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, dot_self, vecMulVec_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have hsq : CFC.sqrt (Mᴴ * M) = B :=
      (CFC.sqrt_eq_iff (Mᴴ * M) B (posSemidef_conjTranspose_mul_self M).nonneg hB0).mpr hBB
    unfold WildeQIT.traceNorm
    rw [hsq, hB, trace_smul, trace_vecMulVec]
    have : y ⬝ᵥ star y = ((nrm y ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct_comm, dot_self]
    rw [this, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
    exact le_refl _

end CT73

namespace CT73

open scoped MatrixOrder

variable {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq A] [DecidableEq B]
  [DecidableEq R]

/-- the `c`-th slice of `X` as a vector on `B × A` -/
def xcol (X : Matrix (B × R) A ℂ) (c : R) : B × A → ℂ := fun p => X (p.1, c) p.2

lemma trAncOuter_eq (X Y : Matrix (B × R) A ℂ) :
    trAncOuter X Y = ∑ c, vecMulVec (xcol X c) (star (xcol Y c)) := by
  ext p q
  simp [trAncOuter, Matrix.sum_apply, vecMulVec_apply, xcol]

lemma nrm_sq_sum (X : Matrix (B × R) A ℂ) :
    ∑ c, nrm (xcol X c) ^ 2 = frobNorm X ^ 2 := by
  unfold nrm frobNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))]
  simp only [fun c => Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
    sq_nonneg ‖xcol X c i‖))]
  simp only [xcol, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma tn_trAncOuter (X Y : Matrix (B × R) A ℂ) :
    WildeQIT.traceNorm (trAncOuter X Y) ≤ frobNorm X * frobNorm Y := by
  rw [trAncOuter_eq]
  refine (tn_sum _ _).trans ?_
  refine (Finset.sum_le_sum (fun c _ => tn_rank_one (xcol X c) (xcol Y c))).trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => nrm (xcol X c)) (fun c => nrm (xcol Y c))
  rw [nrm_sq_sum, nrm_sq_sum] at hcs
  have h0 : 0 ≤ ∑ c, nrm (xcol X c) * nrm (xcol Y c) :=
    Finset.sum_nonneg (fun c _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hX : 0 ≤ frobNorm X := Real.sqrt_nonneg _
  have hY : 0 ≤ frobNorm Y := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (∑ c, nrm (xcol X c) * nrm (xcol Y c) - frobNorm X * frobNorm Y),
    mul_nonneg hX hY]

lemma trAncOuter_sub (X Y Y' : Matrix (B × R) A ℂ) :
    trAncOuter X (Y - Y') = trAncOuter X Y - trAncOuter X Y' := by
  ext p q
  simp only [trAncOuter, of_apply, Matrix.sub_apply, star_sub, mul_sub, Finset.sum_sub_distrib]

end CT73

namespace CT73

open scoped MatrixOrder

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]

lemma re_dot_self (v : I → ℂ) : (star v ⬝ᵥ v).re = nrm v ^ 2 := by
  rw [dot_self, Complex.ofReal_re]

lemma frob_le (V : Matrix I A ℂ) (hV : (1 - Vᴴ * V).PosSemidef) :
    frobNorm V ≤ Real.sqrt (Fintype.card A) := by
  unfold frobNorm
  apply Real.sqrt_le_sqrt
  have h1 := hV.trace_nonneg
  rw [Complex.nonneg_iff] at h1
  have h3 : (Matrix.trace (Vᴴ * V)).re = ∑ i, ∑ j, ‖V i j‖ ^ 2 := by
    have e : Matrix.trace (Vᴴ * V) = ∑ j, ∑ i, star (V i j) * V i j := by
      simp only [Matrix.trace, Matrix.diag_apply, mul_apply, conjTranspose_apply]
    rw [e, Complex.re_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h2 : (Matrix.trace (1 - Vᴴ * V)).re = (Fintype.card A : ℝ) - ∑ i, ∑ j, ‖V i j‖ ^ 2 := by
    rw [trace_sub, trace_one, Complex.sub_re, h3, Complex.natCast_re]
  linarith [h1.1]

/-- the adjoint of a contraction is a contraction -/
lemma adj_contr (W : Matrix I A ℂ) (hW : (1 - Wᴴ * W).PosSemidef) (v : I → ℂ) :
    nrm (Wᴴ *ᵥ v) ^ 2 ≤ nrm v ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = Wᴴ *ᵥ v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = W *ᵥ u := ⟨_, rfl⟩
  rw [← hu]
  have ha : star v ⬝ᵥ w = star u ⬝ᵥ u := by
    rw [hw, dotProduct_mulVec, hu, star_mulVec, conjTranspose_conjTranspose]
  have hb : star u ⬝ᵥ ((Wᴴ * W) *ᵥ u) = star w ⬝ᵥ w := by
    rw [← mulVec_mulVec, dotProduct_mulVec, hw, star_mulVec]
  have hpsd := hW.dotProduct_mulVec_nonneg u
  rw [sub_mulVec, one_mulVec, dotProduct_sub, hb, Complex.nonneg_iff] at hpsd
  have hNw : nrm w ^ 2 ≤ nrm u ^ 2 := by
    have := hpsd.1
    rw [Complex.sub_re, re_dot_self, re_dot_self] at this
    linarith
  have hc : 0 ≤ (star (v - w) ⬝ᵥ (v - w)).re := by rw [re_dot_self]; positivity
  have hstar : (star w ⬝ᵥ v).re = (star v ⬝ᵥ w).re := by
    have : star w ⬝ᵥ v = star (star v ⬝ᵥ w) := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this, Complex.star_def, Complex.conj_re]
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at hc
  simp only [Complex.sub_re] at hc
  rw [hstar, ha, re_dot_self, re_dot_self, re_dot_self] at hc
  linarith

lemma frob_mul_le (Z : Matrix I I ℂ) (W : Matrix I A ℂ) (hW : (1 - Wᴴ * W).PosSemidef) :
    frobNorm (Z * W) ≤ frobNorm Z := by
  unfold frobNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have h := adj_contr W hW (star (Z i))
  unfold nrm at h
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h
  have e1 : ∀ j, ‖(Z * W) i j‖ = ‖(Wᴴ *ᵥ star (Z i)) j‖ := by
    intro j
    simp only [mul_apply, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply]
    rw [← norm_star, star_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [star_mul', mul_comm]
  have e2 : ∀ k, ‖(star (Z i)) k‖ = ‖Z i k‖ := fun k => by simp
  simp only [e1]
  simp only [e2] at h
  exact h

end CT73

open CT73 in
theorem solution (d1 d2 d3 : ℕ) (V W : Matrix (Fin d2 × Fin d3) (Fin d1) ℂ)
    (hV : (1 - Vᴴ * V).PosSemidef) (hW : (1 - Wᴴ * W).PosSemidef)
    (Ux Uy Ux' Uy' : Matrix.unitaryGroup (Fin d2 × Fin d3) ℂ) :
    |WildeQIT.traceNorm (trAncDiff V ((Ux : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) * W)
        ((Uy : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) * W)) / d1 -
      WildeQIT.traceNorm (trAncDiff V ((Ux' : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) * W)
        ((Uy' : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) * W)) / d1| ≤
      Real.sqrt (2 / d1) * Real.sqrt (frobNorm ((Ux : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) -
          (Ux' : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ)) ^ 2 +
        frobNorm ((Uy : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) -
          (Uy' : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ)) ^ 2) := by
  set X := (Ux : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ)
  set Y := (Uy : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ)
  set X' := (Ux' : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ)
  set Y' := (Uy' : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ)
  set a := frobNorm (X - X') with ha
  set b := frobNorm (Y - Y') with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hdiff : trAncDiff V (X * W) (Y * W) - trAncDiff V (X' * W) (Y' * W) =
      trAncOuter V ((X - X') * W) - trAncOuter V ((Y - Y') * W) := by
    unfold trAncDiff
    simp only [Matrix.sub_mul, trAncOuter_sub]
    abel
  have hfV : frobNorm V ≤ Real.sqrt d1 := by
    have := frob_le V hV
    simpa using this
  have hfV0 : 0 ≤ frobNorm V := Real.sqrt_nonneg _
  have hx : WildeQIT.traceNorm (trAncOuter V ((X - X') * W)) ≤ Real.sqrt d1 * a :=
    (tn_trAncOuter V ((X - X') * W)).trans
      (mul_le_mul hfV (frob_mul_le _ W hW) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hy : WildeQIT.traceNorm (trAncOuter V ((Y - Y') * W)) ≤ Real.sqrt d1 * b :=
    (tn_trAncOuter V ((Y - Y') * W)).trans
      (mul_le_mul hfV (frob_mul_le _ W hW) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have htot : |WildeQIT.traceNorm (trAncDiff V (X * W) (Y * W)) -
      WildeQIT.traceNorm (trAncDiff V (X' * W) (Y' * W))| ≤ Real.sqrt d1 * (a + b) := by
    refine (tn_sub_abs _ _).trans ?_
    rw [hdiff, sub_eq_add_neg]
    refine (tn_add _ _).trans ?_
    rw [tn_neg]
    linarith
  rcases Nat.eq_zero_or_pos d1 with hd | hd
  · subst hd
    simp
  · have hdR : (0 : ℝ) < d1 := by exact_mod_cast hd
    have hs : 0 < Real.sqrt d1 := Real.sqrt_pos.mpr hdR
    rw [← sub_div, abs_div, abs_of_pos hdR, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
    have hab : a + b ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (a - b)]
    have hdd : (d1 : ℝ) = Real.sqrt d1 * Real.sqrt d1 := (Real.mul_self_sqrt hdR.le).symm
    calc |WildeQIT.traceNorm (trAncDiff V (X * W) (Y * W)) -
          WildeQIT.traceNorm (trAncDiff V (X' * W) (Y' * W))| / d1
        ≤ Real.sqrt d1 * (a + b) / d1 := div_le_div_of_nonneg_right htot hdR.le
      _ = Real.sqrt d1 * (a + b) / (Real.sqrt d1 * Real.sqrt d1) := by
          rw [Real.mul_self_sqrt hdR.le]
      _ = (a + b) / Real.sqrt d1 := by field_simp
      _ ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) / Real.sqrt d1 :=
          div_le_div_of_nonneg_right hab hs.le
      _ = Real.sqrt 2 / Real.sqrt d1 * Real.sqrt (a ^ 2 + b ^ 2) := by ring
