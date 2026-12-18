-- Prove2me | solution 1 for HuoTam2026.distance_to_equality_set
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:41:12.48148+00:00
-- url     : https://prove2.me/submissions/2176502a-da8d-49e8-9b85-643d415c7f60
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Theorems.hex_52.hex_b4.Thm_HuoTam2026_det_gap_bounds
import Theorems.hex_55.hex_2e.Thm_HuoTam2026_main_quantitative_bound
import Mathlib

open HuoTam2026
open PosPart hiding posPart
open NegPart hiding negPart
open Matrix
open scoped ComplexOrder

private lemma star_mul_self_eq (z : ℂ) : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  apply Complex.ext <;> (simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; try ring)

private lemma tr_wsum {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (f : Fin m → Matrix n n ℂ) :
    ∑ i, w i * (trace (f i)).re = (trace (∑ i, (w i : ℂ) • f i)).re := by
  simp only [trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Finset.mul_sum, Complex.re_sum, zero_mul, sub_zero]
  rw [Finset.sum_comm]

private lemma frobSq_expand {n : Type*} [Fintype n] [DecidableEq n]
    (X A : Matrix n n ℂ) :
    frobSq (X - A) = (trace (Xᴴ * X)).re - (trace (Aᴴ * X)).re - (trace (Aᴴ * X)).re
      + (trace (Aᴴ * A)).re := by
  simp only [frobSq]
  have e : (X - A)ᴴ * (X - A) = Xᴴ * X - (Xᴴ * A + Aᴴ * X) + Aᴴ * A := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e]
  have hcr : Xᴴ * A = (Aᴴ * X)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hcr]
  simp only [Matrix.trace_add, Matrix.trace_sub, Complex.sub_re, Complex.add_re,
    Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  ring

private lemma frob_identity {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z)
    (A : Matrix n n ℂ) :
    ∑ i, w i * frobSq (Z i - A) = (trace (variance w Z)).re + frobSq (wMean w Z - A) := by
  simp only [frobSq_expand, mul_add, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [tr_wsum, tr_wsum, tr_wsum]
  have hsm : (∑ i, (w i : ℂ) • (Aᴴ * Z i)) = Aᴴ * ∑ i, (w i : ℂ) • Z i := by
    simp only [← Matrix.mul_smul, Matrix.mul_sum]
  rw [hsm]
  have hsum1 : (∑ i, (w i : ℂ)) = 1 := by exact_mod_cast h.sum_one
  simp only [← Finset.sum_smul, hsum1, one_smul, variance, wSecond, wMean,
    Matrix.trace_sub, Complex.sub_re]
  ring

private lemma frobSq_add_I {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    frobSq (A + Complex.I • B) = frobSq A + frobSq B := by
  simp only [frobSq]
  have e : (A + Complex.I • B)ᴴ * (A + Complex.I • B) =
      Aᴴ * A + Bᴴ * B + Complex.I • (Aᴴ * B - B * A) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Complex.star_def, Complex.conj_I,
      neg_smul, neg_mul, hB.eq, smul_add, smul_neg, smul_smul, Complex.I_mul_I, neg_neg,
      one_smul, smul_sub]
    abel
  rw [e]
  have ht : trace (Aᴴ * B) = trace (B * A) := by
    rw [Matrix.trace_mul_comm, hA.eq]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, ht, add_zero, mul_zero, sub_self]

private lemma isHermitian_rePart {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    (rePart X).IsHermitian := by
  ext i j
  simp only [rePart, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_ofNat, map_add,
    Complex.conj_conj]
  ring

private lemma isHermitian_imPart {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    (imPart X).IsHermitian := by
  ext i j
  simp only [imPart, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, Complex.star_def, map_mul, map_inv₀, Complex.conj_I, map_ofNat,
    map_sub, Complex.conj_conj]
  have h1 : (2 * -Complex.I)⁻¹ = -(2 * Complex.I)⁻¹ := by
    rw [mul_neg, inv_neg]
  rw [h1]
  ring

private lemma posPart_sub_negPart_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    HuoTam2026.posPart hH - HuoTam2026.negPart hH = H := by
  conv_rhs => rw [hH.spectral_theorem]
  simp only [HuoTam2026.posPart, HuoTam2026.negPart, Unitary.conjStarAlgAut_apply]
  have hdiag : (diagonal fun k => ((max (hH.eigenvalues k) 0 : ℝ) : ℂ)) -
      diagonal (fun k => ((max (-hH.eigenvalues k) 0 : ℝ) : ℂ)) =
      diagonal (Complex.ofReal ∘ hH.eigenvalues) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, diagonal_apply_eq, Function.comp_apply]
      norm_cast
      rcases le_total 0 (hH.eigenvalues i) with h | h
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp [hij]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiag]; rfl

private lemma ppPS {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : (HuoTam2026.posPart hH).PosSemidef := by
  simp only [HuoTam2026.posPart, Unitary.conjStarAlgAut_apply]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe (U := hH.eigenvectorUnitary))]
  exact Matrix.PosSemidef.diagonal (fun k => by positivity)

private lemma negPart_posSemidef {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : (HuoTam2026.negPart hH).PosSemidef := by
  simp only [HuoTam2026.negPart, Unitary.conjStarAlgAut_apply]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe (U := hH.eigenvectorUnitary))]
  exact Matrix.PosSemidef.diagonal (fun k => by positivity)

private lemma frobSq_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : 0 ≤ frobSq A := by
  unfold frobSq
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  rw [star_mul_self_eq, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private lemma frobSq_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : frobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    unfold frobSq at h
    simp only [trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum] at h
    have hsum : ∑ i : n, ∑ j : n, Complex.normSq (A j i) = 0 := by
      convert h using 1
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [star_mul_self_eq, Complex.ofReal_re]
    have hle : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ ∑ j : n, Complex.normSq (A j i) :=
      fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)
    have hi := Finset.sum_eq_zero_iff_of_nonneg hle |>.mp hsum
    ext j i
    have hj := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (A k i)) |>.mp
      (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hj
  · intro h; subst h; simp [frobSq]

private lemma posSemidef_trace_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (trace (A * B)).re := by
  have hAh := hA.isHermitian
  let U : Matrix n n ℂ := (hAh.eigenvectorUnitary : Matrix n n ℂ)
  have hA_spec : A = U * diagonal (fun k => (hAh.eigenvalues k : ℂ)) * star U :=
    hAh.spectral_theorem
  have hM : (star U * B * U).PosSemidef := by
    have hst : star U * B * U = star U * B * star (star U) := by simp
    rw [hst]
    exact ((Unitary.isUnit_coe (U := hAh.eigenvectorUnitary)).star.posSemidef_star_right_conjugate_iff).mpr hB
  have htr : trace (A * B) = trace (diagonal (fun k => (hAh.eigenvalues k : ℂ)) * (star U * B * U)) := by
    conv_lhs => rw [hA_spec]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [htr]
  simp only [trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum]
  refine Finset.sum_nonneg (fun k _ => ?_)
  have hk_ev : 0 ≤ hAh.eigenvalues k := hA.eigenvalues_nonneg k
  have hk_diag : 0 ≤ (star U * B * U) k k := by
    have hdp := hM.dotProduct_mulVec_nonneg (Pi.single k (1 : ℂ))
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hdp
  have hk_diag_re : 0 ≤ ((star U * B * U) k k).re := (RCLike.nonneg_iff.mp hk_diag).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hk_ev hk_diag_re

private lemma posSemidef_entry_eq_zero_of_diag_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) {i : n} (hii : M i i = 0) (j : n) :
    M i j = 0 := by
  by_contra hij
  have hpos : 0 < Complex.normSq (M i j) := Complex.normSq_pos.mpr hij
  let r : ℝ := (M j j).re + 1
  let c : ℂ := ((-r / Complex.normSq (M i j) : ℝ) : ℂ) * M i j
  let v : n → ℂ := c • Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ)
  have hv := hM.dotProduct_mulVec_nonneg v
  have hMh := hM.isHermitian
  have hji : M j i = star (M i j) := by
    have := congrFun (congrFun hMh.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hsab : ∀ a b : n, Pi.single a (1 : ℂ) ⬝ᵥ M *ᵥ Pi.single b (1 : ℂ) = M a b := fun a b => by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hsstar : ∀ a : n, star (Pi.single a (1 : ℂ) : n → ℂ) = Pi.single a (1 : ℂ) := fun a => by
    funext x
    by_cases hx : x = a <;> simp [hx]
  have hcalc : (star v ⬝ᵥ M *ᵥ v) =
      star c * c * M i i + star c * M i j + c * M j i + M j j := by
    simp only [v, dotProduct_add, add_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, star_add, star_smul, smul_eq_mul, hsstar, hsab]
    ring
  rw [hcalc, hii, hji] at hv
  have hv_re : 0 ≤ (star c * c * 0 + star c * M i j + c * star (M i j) + M j j).re := by
    simpa using (RCLike.nonneg_iff.mp hv).1
  have hMjj_nn : 0 ≤ (M j j).re := by
    have hvj := hM.dotProduct_mulVec_nonneg (Pi.single j (1 : ℂ))
    have hjj_eq : star (Pi.single j (1 : ℂ)) ⬝ᵥ M *ᵥ Pi.single j (1 : ℂ) = M j j := by
      rw [hsstar, hsab]
    rw [hjj_eq] at hvj
    exact (RCLike.nonneg_iff.mp hvj).1
  have h1 : star c * M i j = ((-r : ℝ) : ℂ) := by
    simp only [c, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hmul : star (M i j) * M i j = ((Complex.normSq (M i j) : ℝ) : ℂ) := star_mul_self_eq (M i j)
    calc (((-r / Complex.normSq (M i j) : ℝ) : ℂ)) * star (M i j) * M i j
        = (((-r / Complex.normSq (M i j) : ℝ) : ℂ)) * (star (M i j) * M i j) := by ring
      _ = (((-r / Complex.normSq (M i j) : ℝ) : ℂ)) * ((Complex.normSq (M i j) : ℝ) : ℂ) := by rw [hmul]
      _ = ((-r : ℝ) : ℂ) := by
          push_cast
          field_simp [ne_of_gt hpos]
  have h2 : c * star (M i j) = ((-r : ℝ) : ℂ) := by
    have hst : star (star c * M i j) = c * star (M i j) := by
      simp [star_mul, mul_comm]
    rw [← hst, h1, Complex.star_def, Complex.conj_ofReal]
  rw [mul_zero, zero_add, h1, h2] at hv_re
  simp only [Complex.add_re, Complex.ofReal_re] at hv_re
  linarith [show r = (M j j).re + 1 from rfl]

private lemma posSemidef_sq_eq_imp_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hsq : A * A = B * B) :
    A = B := by
  let C : Matrix n n ℂ := A + B
  let D : Matrix n n ℂ := A - B
  have hC : C.PosSemidef := hA.add hB
  have hCD : C * D + D * C = 0 := by
    simp only [C, D, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    rw [hsq]; abel
  have hCh := hC.isHermitian
  let U : Matrix n n ℂ := (hCh.eigenvectorUnitary : Matrix n n ℂ)
  have hUUh : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUhU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hC_spec : C = U * diagonal (fun k => (hCh.eigenvalues k : ℂ)) * star U :=
    hCh.spectral_theorem
  let c : n → ℝ := hCh.eigenvalues
  have hc_nonneg : ∀ k, 0 ≤ c k := hC.eigenvalues_nonneg
  let A' : Matrix n n ℂ := star U * A * U
  let B' : Matrix n n ℂ := star U * B * U
  let D' : Matrix n n ℂ := star U * D * U
  have hA'_psd : A'.PosSemidef := by
    have hst : A' = star U * A * star (star U) := by simp [A']
    rw [hst]
    exact ((Unitary.isUnit_coe (U := hCh.eigenvectorUnitary)).star.posSemidef_star_right_conjugate_iff).mpr hA
  have hB'_psd : B'.PosSemidef := by
    have hst : B' = star U * B * star (star U) := by simp [B']
    rw [hst]
    exact ((Unitary.isUnit_coe (U := hCh.eigenvectorUnitary)).star.posSemidef_star_right_conjugate_iff).mpr hB
  have hC'_diag : star U * C * U = diagonal (fun k => (c k : ℂ)) := by
    conv_lhs => rw [hC_spec]
    simp only [c, Matrix.mul_assoc]
    rw [hUhU, Matrix.mul_one, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
  have hCD' : diagonal (fun k => (c k : ℂ)) * D' + D' * diagonal (fun k => (c k : ℂ)) = 0 := by
    have h1 : star U * (C * D + D * C) * U = 0 := by rw [hCD, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul] at h1
    have hL : star U * (C * D) * U = (star U * C * U) * D' := by
      simp only [D', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), hUUh, Matrix.one_mul]
    have hR : star U * (D * C) * U = D' * (star U * C * U) := by
      simp only [D', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), hUUh, Matrix.one_mul]
    rw [hL, hR, hC'_diag] at h1
    exact h1
  have hD'_zero : D' = 0 := by
    ext i j
    have hij := congrFun (congrFun hCD' i) j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at hij
    have hfactor : ((c i + c j : ℝ) : ℂ) * D' i j = 0 := by
      push_cast; linear_combination hij
    rcases eq_or_lt_of_le (add_nonneg (hc_nonneg i) (hc_nonneg j)) with hsum0 | hsumpos
    · have hci : c i = 0 := by linarith [hc_nonneg i, hc_nonneg j]
      have hABii : A' i i + B' i i = (c i : ℂ) := by
        have hsum_eq : A' + B' = star U * C * U := by
          simp only [A', B', C, Matrix.mul_add, Matrix.add_mul]
        have := congrFun (congrFun hsum_eq i) i
        rw [hC'_diag] at this
        simpa using this
      rw [hci] at hABii
      have hAii_nn : 0 ≤ A' i i := by
        have hdp := hA'_psd.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ))
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hdp
      have hBii_nn : 0 ≤ B' i i := by
        have hdp := hB'_psd.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ))
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hdp
      have hAii_re : 0 ≤ (A' i i).re := by simpa using (RCLike.nonneg_iff.mp hAii_nn).1
      have hAii_im := (RCLike.nonneg_iff.mp hAii_nn).2
      have hBii_re : 0 ≤ (B' i i).re := by simpa using (RCLike.nonneg_iff.mp hBii_nn).1
      have hBii_im := (RCLike.nonneg_iff.mp hBii_nn).2
      have hre : (A' i i).re + (B' i i).re = 0 := by
        have := congrArg Complex.re hABii; simpa using this
      have hAii0 : A' i i = 0 := Complex.ext (by simp only [Complex.zero_re]; linarith) (by simpa using hAii_im)
      have hBii0 : B' i i = 0 := Complex.ext (by simp only [Complex.zero_re]; linarith) (by simpa using hBii_im)
      have hAij := posSemidef_entry_eq_zero_of_diag_eq_zero hA'_psd hAii0 j
      have hBij := posSemidef_entry_eq_zero_of_diag_eq_zero hB'_psd hBii0 j
      have hD'eq : D' = A' - B' := by
        simp only [D', A', B', D, Matrix.mul_sub, Matrix.sub_mul]
      rw [hD'eq]; simp [hAij, hBij]
    · exact (mul_eq_zero.mp hfactor).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hsumpos))
  have hD0 : D = 0 := by
    calc D = (U * star U) * D * (U * star U) := by rw [hUUh, Matrix.one_mul, Matrix.mul_one]
      _ = U * D' * star U := by simp only [D', Matrix.mul_assoc]
      _ = 0 := by rw [hD'_zero, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.mp hD0

private lemma finm_nonempty {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) : Nonempty (Fin m) := by
  have h1 : (0 : ℝ) < ∑ i : Fin m, w i := by rw [h.sum_one]; norm_num
  have h2 : 0 < m := by
    by_contra hm
    push Not at hm
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    subst this
    simp at h1
  exact ⟨⟨0, h2⟩⟩

private lemma one_sub_wSecond_posDef {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    (1 - wSecond w Z).PosDef := by
  have hsum : (1 - wSecond w Z) = ∑ i : Fin m, (w i : ℂ) • (1 - (Z i)ᴴ * Z i) := by
    have h1 : (∑ i : Fin m, (w i : ℂ) • (1 : Matrix n n ℂ)) = 1 := by
      simp only [← Finset.sum_smul]
      have hsum1 : (∑ i : Fin m, (w i : ℂ)) = 1 := by exact_mod_cast h.sum_one
      rw [hsum1, one_smul]
    rw [show (∑ i : Fin m, (w i : ℂ) • (1 - (Z i)ᴴ * Z i)) =
        (∑ i : Fin m, (w i : ℂ) • (1 : Matrix n n ℂ)) - wSecond w Z from by
      simp only [wSecond, smul_sub, Finset.sum_sub_distrib], h1]
  rw [hsum]
  have _ : Nonempty (Fin m) := finm_nonempty w Z h
  exact Matrix.posDef_sum Finset.univ_nonempty
    (fun i _ => (h.contr i).smul (by exact_mod_cast h.pos i))

private lemma variance_eq_sum {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    variance w Z = ∑ i : Fin m, (w i : ℂ) • ((Z i - wMean w Z)ᴴ * (Z i - wMean w Z)) := by
  have hsum1 : (∑ i : Fin m, (w i : ℂ)) = 1 := by exact_mod_cast h.sum_one
  simp only [sub_mul, mul_sub, Matrix.conjTranspose_sub, smul_sub, Finset.sum_sub_distrib]
  have hL : (∑ i : Fin m, (w i : ℂ) • ((Z i)ᴴ * wMean w Z)) = (wMean w Z)ᴴ * wMean w Z := by
    simp only [← Matrix.smul_mul, ← Finset.sum_mul]
    congr 1
    simp only [wMean, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
  have hR : (∑ i : Fin m, (w i : ℂ) • ((wMean w Z)ᴴ * Z i)) = (wMean w Z)ᴴ * wMean w Z := by
    simp only [← Matrix.mul_smul, ← Matrix.mul_sum]
    rfl
  have hC : (∑ i : Fin m, (w i : ℂ) • ((wMean w Z)ᴴ * wMean w Z)) = (wMean w Z)ᴴ * wMean w Z := by
    rw [← Finset.sum_smul, hsum1, one_smul]
  rw [hL, hR, hC]
  unfold variance wSecond
  abel

private lemma variance_posSemidef {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    (variance w Z).PosSemidef := by
  rw [variance_eq_sum w Z h]
  exact Matrix.posSemidef_sum Finset.univ
    (fun i _ => (Matrix.posSemidef_conjTranspose_mul_self (Z i - wMean w Z)).smul
      (by exact_mod_cast le_of_lt (h.pos i)))

private lemma one_sub_wMean_sq_posDef {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    (1 - (wMean w Z)ᴴ * wMean w Z).PosDef := by
  have : (1 - (wMean w Z)ᴴ * wMean w Z) = (1 - wSecond w Z) + variance w Z := by
    unfold variance wSecond
    abel
  rw [this]
  exact (one_sub_wSecond_posDef w Z h).add_posSemidef (variance_posSemidef w Z h)

private lemma one_sub_rePart_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : IsStrictContraction W) :
    (1 - rePart W).PosDef := by
  have hid : (2 : ℂ) • (1 - rePart W) = (1 - Wᴴ * W) + (1 - W)ᴴ * (1 - W) := by
    unfold rePart
    have hs : (2 : ℂ) • (2 : ℂ)⁻¹ • (W + Wᴴ) = W + Wᴴ := by
      rw [smul_smul]; norm_num
    rw [smul_sub, hs]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [show (2 : ℂ) • (1 : Matrix n n ℂ) = 1 + 1 from two_smul ℂ 1]
    abel
  have h2pd : ((2 : ℂ) • (1 - rePart W)).PosDef := by
    rw [hid]
    exact hW.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self (1 - W))
  have hsmul : ((2 : ℝ)⁻¹ : ℂ) • ((2 : ℂ) • (1 - rePart W)) = 1 - rePart W := by
    rw [smul_smul]; norm_num
  rw [← hsmul]
  exact h2pd.smul (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)

private lemma one_sub_diagonal {n : Type*} [DecidableEq n] (d : n → ℂ) :
    (1 : Matrix n n ℂ) - diagonal d = diagonal (fun k => 1 - d k) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma one_sub_posPart_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : IsStrictContraction W) (hH : (rePart W).IsHermitian) :
    (1 - HuoTam2026.posPart hH).PosDef := by
  have h1H := one_sub_rePart_posDef hW
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUUh : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUunit : IsUnit U := Unitary.isUnit_coe
  have h1H_spec : 1 - rePart W = U * diagonal (fun k => ((1 - hH.eigenvalues k : ℝ) : ℂ)) * star U := by
    calc 1 - rePart W
        = U * (1 : Matrix n n ℂ) * star U - rePart W := by rw [Matrix.mul_one, hUUh]
      _ = U * (1 : Matrix n n ℂ) * star U -
            U * diagonal (fun k => (hH.eigenvalues k : ℂ)) * star U := by
          congr 1; exact hH.spectral_theorem
      _ = U * (1 - diagonal (fun k => (hH.eigenvalues k : ℂ))) * star U := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * diagonal (fun k => ((1 - hH.eigenvalues k : ℝ) : ℂ)) * star U := by
          rw [one_sub_diagonal]; push_cast; rfl
  rw [h1H_spec, hUunit.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff] at h1H
  have hlt1 : ∀ k, hH.eigenvalues k < 1 := fun k => by
    have hk : 0 < 1 - hH.eigenvalues k := by simpa using (RCLike.pos_iff.mp (h1H k)).1
    linarith
  have h1pp_spec : 1 - HuoTam2026.posPart hH =
      U * diagonal (fun k => ((1 - max (hH.eigenvalues k) 0 : ℝ) : ℂ)) * star U := by
    calc 1 - HuoTam2026.posPart hH
        = U * (1 : Matrix n n ℂ) * star U -
            U * diagonal (fun k => ((max (hH.eigenvalues k) 0 : ℝ) : ℂ)) * star U := by
          rw [Matrix.mul_one, hUUh]; rfl
      _ = U * (1 - diagonal (fun k => ((max (hH.eigenvalues k) 0 : ℝ) : ℂ))) * star U := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * diagonal (fun k => ((1 - max (hH.eigenvalues k) 0 : ℝ) : ℂ)) * star U := by
          rw [one_sub_diagonal]; push_cast; rfl
  rw [h1pp_spec, hUunit.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]
  intro k
  rw [RCLike.pos_iff]
  exact ⟨by simpa using sub_pos.mpr (max_lt (hlt1 k) one_pos), by simp⟩

private lemma posPart_mul_negPart_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    HuoTam2026.posPart hH * HuoTam2026.negPart hH = 0 := by
  simp only [HuoTam2026.posPart, HuoTam2026.negPart, Unitary.conjStarAlgAut_apply]
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUhU : star U * U = 1 := Unitary.coe_star_mul_self _
  calc (U * diagonal fun k => ((max (hH.eigenvalues k) 0 : ℝ) : ℂ)) * star U *
        ((U * diagonal fun k => ((max (-hH.eigenvalues k) 0 : ℝ) : ℂ)) * star U)
      = U * diagonal (fun k => ((max (hH.eigenvalues k) 0 : ℝ) : ℂ)) * (star U * U) *
          diagonal (fun k => ((max (-hH.eigenvalues k) 0 : ℝ) : ℂ)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun k => ((max (hH.eigenvalues k) 0 : ℝ) : ℂ)) *
          diagonal (fun k => ((max (-hH.eigenvalues k) 0 : ℝ) : ℂ))) * star U := by
        rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * 0 * star U := by
        congr 2; rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [diagonal_apply_eq, Matrix.zero_apply]
          norm_cast
          rcases le_total 0 (hH.eigenvalues i) with hi | hi
          · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
          · simp [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]
        · simp [hij]
    _ = 0 := by rw [Matrix.mul_zero, Matrix.zero_mul]

private lemma frobSq_sub_min_posPart {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hH : (rePart W).IsHermitian) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    frobSq (HuoTam2026.negPart hH) ≤ frobSq (rePart W - A) ∧
      (frobSq (rePart W - A) = frobSq (HuoTam2026.negPart hH) → A = HuoTam2026.posPart hH) := by
  let X := HuoTam2026.posPart hH - A
  let Y := HuoTam2026.negPart hH
  have hXY : rePart W - A = X - Y := by
    have hsp := posPart_sub_negPart_eq hH
    have : rePart W - A = (HuoTam2026.posPart hH - HuoTam2026.negPart hH) - A :=
      congrArg (· - A) hsp.symm
    rw [this]; simp only [X, Y]; abel
  have hX_herm : X.IsHermitian := (ppPS hH).isHermitian.sub hA.isHermitian
  have hY_herm : Y.IsHermitian := (negPart_posSemidef hH).isHermitian
  have hexp : frobSq (rePart W - A) =
      frobSq X + frobSq Y + 2 * (trace (A * Y)).re := by
    rw [hXY, frobSq_expand]
    have hXh : Xᴴ = X := hX_herm.eq
    have hYh : Yᴴ = Y := hY_herm.eq
    have htr : trace (Yᴴ * X) = - trace (A * Y) := by
      rw [hYh, Matrix.trace_mul_comm]
      have hpm : HuoTam2026.posPart hH * Y = 0 := posPart_mul_negPart_eq_zero hH
      simp only [X, Matrix.sub_mul, hpm, zero_sub, Matrix.trace_neg]
    rw [htr]
    simp only [frobSq, Complex.neg_re]
    ring
  have hnn_tr : 0 ≤ (trace (A * Y)).re := posSemidef_trace_mul_nonneg hA (negPart_posSemidef hH)
  have hnn_X : 0 ≤ frobSq X := frobSq_nonneg X
  constructor
  · linarith
  · intro heq
    have hX0 : frobSq X = 0 := by linarith
    have hXzero : X = 0 := (frobSq_eq_zero_iff X).mp hX0
    exact (sub_eq_zero.mp hXzero).symm

private lemma absMat_posSemidef {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    (absMat W).PosSemidef := by
  simp only [absMat, Unitary.conjStarAlgAut_apply]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe)]
  apply Matrix.PosSemidef.diagonal
  intro k
  simp only [Pi.zero_apply]
  rw [RCLike.nonneg_iff]
  exact ⟨by simp [singVal, Real.sqrt_nonneg], by simp⟩

private lemma absMat_sq_eq {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    absMat W * absMat W = Wᴴ * W := by
  have hWh := isHermitian_conjTranspose_mul_self W
  let U : Matrix n n ℂ := (hWh.eigenvectorUnitary : Matrix n n ℂ)
  have hUhU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : Wᴴ * W = U * diagonal (fun k => (hWh.eigenvalues k : ℂ)) * star U :=
    hWh.spectral_theorem
  have hnn : ∀ k, 0 ≤ hWh.eigenvalues k :=
    (Matrix.posSemidef_conjTranspose_mul_self W).eigenvalues_nonneg
  calc absMat W * absMat W
      = (U * diagonal (fun k => (singVal W k : ℂ)) * star U) *
          (U * diagonal (fun k => (singVal W k : ℂ)) * star U) := rfl
    _ = U * (diagonal (fun k => (singVal W k : ℂ)) * diagonal (fun k => (singVal W k : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hUhU, Matrix.one_mul]
    _ = U * diagonal (fun k => (hWh.eigenvalues k : ℂ)) * star U := by
        congr 2; rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext k
        norm_cast
        exact Real.mul_self_sqrt (hnn k)
    _ = Wᴴ * W := hspec.symm

private lemma one_sub_absMat_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : IsStrictContraction W) :
    (1 - absMat W).PosDef := by
  have hWh := isHermitian_conjTranspose_mul_self W
  let U : Matrix n n ℂ := (hWh.eigenvectorUnitary : Matrix n n ℂ)
  have hUUh : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUunit : IsUnit U := Unitary.isUnit_coe
  have h1W_spec : 1 - Wᴴ * W = U * diagonal (fun k => ((1 - hWh.eigenvalues k : ℝ) : ℂ)) * star U := by
    calc 1 - Wᴴ * W
        = U * (1 : Matrix n n ℂ) * star U -
            U * diagonal (fun k => (hWh.eigenvalues k : ℂ)) * star U := by
          rw [Matrix.mul_one, hUUh]
          congr 1
          exact hWh.spectral_theorem
      _ = U * (1 - diagonal (fun k => (hWh.eigenvalues k : ℂ))) * star U := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * diagonal (fun k => ((1 - hWh.eigenvalues k : ℝ) : ℂ)) * star U := by
          rw [one_sub_diagonal]; push_cast; rfl
  have h1W : (1 - Wᴴ * W).PosDef := hW
  rw [h1W_spec, hUunit.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff] at h1W
  have hlt1 : ∀ k, singVal W k < 1 := by
    intro k
    have hk : 0 < 1 - hWh.eigenvalues k := by simpa using (RCLike.pos_iff.mp (h1W k)).1
    unfold singVal
    rw [Real.sqrt_lt' one_pos]
    linarith
  have h1a_spec : 1 - absMat W = U * diagonal (fun k => ((1 - singVal W k : ℝ) : ℂ)) * star U := by
    calc 1 - absMat W
        = U * (1 : Matrix n n ℂ) * star U -
            U * diagonal (fun k => (singVal W k : ℂ)) * star U := by
          rw [Matrix.mul_one, hUUh]; rfl
      _ = U * (1 - diagonal (fun k => (singVal W k : ℂ))) * star U := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * diagonal (fun k => ((1 - singVal W k : ℝ) : ℂ)) * star U := by
          rw [one_sub_diagonal]; push_cast; rfl
  rw [h1a_spec, hUunit.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]
  intro k
  rw [RCLike.pos_iff]
  exact ⟨by simpa using sub_pos.mpr (hlt1 k), by simp⟩

private lemma absMat_eq_self_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : absMat A = A := by
  apply posSemidef_sq_eq_imp_eq (absMat_posSemidef A) hA
  rw [absMat_sq_eq, hA.isHermitian.eq]

private lemma frobSq_sub_absMat_le {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : IsStrictContraction W) :
    frobSq (W - absMat W) ≤ 2 * (traceAbsPow W 1 - (trace W).re) := by
  have hWh := isHermitian_conjTranspose_mul_self W
  let U : Matrix n n ℂ := (hWh.eigenvectorUnitary : Matrix n n ℂ)
  have hUUh : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUhU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUunit : IsUnit U := Unitary.isUnit_coe
  let σ : n → ℝ := singVal W
  have hσ_nn : ∀ k, 0 ≤ σ k := fun k => Real.sqrt_nonneg _
  have hσ_lt1 : ∀ k, σ k < 1 := by
    have h1W_spec : 1 - Wᴴ * W = U * diagonal (fun k => ((1 - hWh.eigenvalues k : ℝ) : ℂ)) * star U := by
      calc 1 - Wᴴ * W
          = U * (1 : Matrix n n ℂ) * star U -
              U * diagonal (fun k => (hWh.eigenvalues k : ℂ)) * star U := by
            rw [Matrix.mul_one, hUUh]; congr 1; exact hWh.spectral_theorem
        _ = U * (1 - diagonal (fun k => (hWh.eigenvalues k : ℂ))) * star U := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = U * diagonal (fun k => ((1 - hWh.eigenvalues k : ℝ) : ℂ)) * star U := by
            rw [one_sub_diagonal]; push_cast; rfl
    have h1W : (1 - Wᴴ * W).PosDef := hW
    rw [h1W_spec, hUunit.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff] at h1W
    intro k
    have hk : 0 < 1 - hWh.eigenvalues k := by simpa using (RCLike.pos_iff.mp (h1W k)).1
    exact (Real.sqrt_lt' one_pos).mpr (by linarith)
  let A : Matrix n n ℂ := star U * W * U
  have hAh : Aᴴ = star U * Wᴴ * U := by
    simp only [A, Matrix.conjTranspose_mul]
    have hs1 : (star U)ᴴ = U := conjTranspose_conjTranspose U
    have hs2 : Uᴴ = star U := rfl
    rw [hs1, hs2, Matrix.mul_assoc]
  have hAA : Aᴴ * A = diagonal (fun k => ((σ k ^ 2 : ℝ) : ℂ)) := by
    rw [hAh]
    calc (star U * Wᴴ * U) * (star U * W * U)
        = star U * Wᴴ * (U * star U) * W * U := by simp only [Matrix.mul_assoc]
      _ = star U * (Wᴴ * W) * U := by rw [hUUh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = star U * (U * diagonal (fun k => (hWh.eigenvalues k : ℂ)) * star U) * U := by
          congr 2; exact hWh.spectral_theorem
      _ = (star U * U) * diagonal (fun k => (hWh.eigenvalues k : ℂ)) * (star U * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun k => ((σ k ^ 2 : ℝ) : ℂ)) := by
          rw [hUhU, Matrix.one_mul, Matrix.mul_one]
          congr 1; ext k; norm_cast
          unfold σ singVal
          rw [sq, Real.mul_self_sqrt ((Matrix.posSemidef_conjTranspose_mul_self W).eigenvalues_nonneg k)]
  have hA_re_le : ∀ k, (A k k).re ≤ σ k := by
    intro k
    have hkk : (Aᴴ * A) k k = ((σ k ^ 2 : ℝ) : ℂ) := by rw [hAA]; simp
    have hsum : ((Aᴴ * A) k k).re = ∑ j, Complex.normSq (A j k) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [star_mul_self_eq, Complex.ofReal_re]
    have hnsq_le : Complex.normSq (A k k) ≤ σ k ^ 2 := by
      have h1 : Complex.normSq (A k k) ≤ ∑ j, Complex.normSq (A j k) :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (A j k)) (Finset.mem_univ k)
      have h2 : ((Aᴴ * A) k k).re = σ k ^ 2 := by
        rw [hkk, Complex.ofReal_re]
      linarith
    have hre_sq : (A k k).re ^ 2 ≤ σ k ^ 2 := by
      have hns : (A k k).re ^ 2 ≤ Complex.normSq (A k k) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (A k k).im]
      linarith
    nlinarith [hσ_nn k]
  have hfrob_eq : frobSq (W - absMat W) = 2 * ∑ k, (σ k ^ 2 - σ k * (A k k).re) := by
    rw [frobSq_expand]
    have ha_herm : (absMat W)ᴴ = absMat W := (absMat_posSemidef W).isHermitian.eq
    rw [ha_herm, absMat_sq_eq]
    have htr1 : (trace (Wᴴ * W)).re = ∑ k, σ k ^ 2 := by
      have htr_eq : trace (Aᴴ * A) = trace (Wᴴ * W) := by
        rw [hAh]
        calc trace ((star U * Wᴴ * U) * (star U * W * U))
            = trace (star U * (Wᴴ * (U * star U) * W) * U) := by simp only [Matrix.mul_assoc]
          _ = trace ((star U * (Wᴴ * W)) * U) := by rw [hUUh, Matrix.mul_one]
          _ = trace ((U * star U) * (Wᴴ * W)) := by rw [Matrix.trace_mul_comm _ U, Matrix.mul_assoc]
          _ = trace (Wᴴ * W) := by rw [hUUh, Matrix.one_mul]
      rw [← htr_eq, hAA, Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      norm_cast
    have htr2 : (trace (absMat W * W)).re = ∑ k, σ k * (A k k).re := by
      have htr_eq : trace (absMat W * W) = trace (diagonal (fun k => (σ k : ℂ)) * A) := by
        calc trace (absMat W * W)
            = trace (U * diagonal (fun k => (σ k : ℂ)) * star U * W) := rfl
          _ = trace (diagonal (fun k => (σ k : ℂ)) * (star U * W * U)) := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
              simp only [Matrix.mul_assoc]
      rw [htr_eq]
      simp only [trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp
    rw [htr1, htr2, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hrhs_eq : 2 * (traceAbsPow W 1 - (trace W).re) = 2 * ∑ k, (σ k - (A k k).re) := by
    have htrW : trace A = trace W := by
      calc trace A = trace ((star U * W) * U) := rfl
        _ = trace ((U * star U) * W) := by rw [Matrix.trace_mul_comm _ U, Matrix.mul_assoc]
        _ = trace W := by rw [hUUh, Matrix.one_mul]
    rw [← htrW]
    unfold traceAbsPow
    simp only [pow_one, trace, Matrix.diag_apply, Complex.re_sum, ← Finset.sum_sub_distrib]
    rfl
  rw [hfrob_eq, hrhs_eq]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have h1 : 0 ≤ (1 - σ k) * (σ k - (A k k).re) :=
    mul_nonneg (sub_nonneg.mpr (le_of_lt (hσ_lt1 k))) (sub_nonneg.mpr (hA_re_le k))
  linarith

private lemma trace_mul_le_traceAbsPow {n : Type*} [Fintype n] [DecidableEq n]
    {R X : Matrix n n ℂ} (hR : (1 - Rᴴ * R).PosSemidef) :
    (trace (Rᴴ * X)).re ≤ traceAbsPow X 1 := by
  have hXh := isHermitian_conjTranspose_mul_self X
  let UX : Matrix n n ℂ := (hXh.eigenvectorUnitary : Matrix n n ℂ)
  have hUUh : UX * star UX = 1 := Unitary.coe_mul_star_self _
  have hUhU : star UX * UX = 1 := Unitary.coe_star_mul_self _
  let τ : n → ℝ := singVal X
  have hτ_nn : ∀ k, 0 ≤ τ k := fun k => Real.sqrt_nonneg _
  let P : Matrix n n ℂ := R * UX
  let Y : Matrix n n ℂ := X * UX
  have hPh : Pᴴ = star UX * Rᴴ := by
    simp only [P, Matrix.conjTranspose_mul]; rfl
  have htr : trace (Pᴴ * Y) = trace (Rᴴ * X) := by
    rw [hPh]
    calc trace (star UX * Rᴴ * (X * UX))
        = trace ((star UX * (Rᴴ * X)) * UX) := by simp only [Matrix.mul_assoc]
      _ = trace ((UX * star UX) * (Rᴴ * X)) := by rw [Matrix.trace_mul_comm _ UX, Matrix.mul_assoc]
      _ = trace (Rᴴ * X) := by rw [hUUh, Matrix.one_mul]
  have hP_col : ∀ k, ∑ j, Complex.normSq (P j k) ≤ 1 := by
    intro k
    have h1R : (1 - Pᴴ * P).PosSemidef := by
      have hPP : Pᴴ * P = star UX * (Rᴴ * R) * UX := by
        rw [hPh]; simp only [P, Matrix.mul_assoc]
      have h1P : 1 - Pᴴ * P = star UX * (1 - Rᴴ * R) * UX := by
        rw [hPP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUhU]
      rw [h1P]
      have hst : star UX * (1 - Rᴴ * R) * UX = star UX * (1 - Rᴴ * R) * star (star UX) := by simp
      rw [hst]
      exact ((Unitary.isUnit_coe (U := hXh.eigenvectorUnitary)).star.posSemidef_star_right_conjugate_iff).mpr hR
    have hdp := h1R.dotProduct_mulVec_nonneg (Pi.single k (1 : ℂ))
    have hkk : 0 ≤ ((1 - Pᴴ * P) k k).re := by
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using (RCLike.nonneg_iff.mp hdp).1
    have hsum : ((Pᴴ * P) k k).re = ∑ j, Complex.normSq (P j k) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [star_mul_self_eq, Complex.ofReal_re]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hkk
    linarith
  have hY_col : ∀ k, ∑ j, Complex.normSq (Y j k) = τ k ^ 2 := by
    intro k
    have hYh : Yᴴ = star UX * Xᴴ := by
      simp only [Y, Matrix.conjTranspose_mul]; rfl
    have hYY : Yᴴ * Y = diagonal (fun i => ((τ i ^ 2 : ℝ) : ℂ)) := by
      rw [hYh]
      calc (star UX * Xᴴ) * (X * UX)
          = star UX * (Xᴴ * X) * UX := by simp only [Matrix.mul_assoc]
        _ = star UX * (UX * diagonal (fun i => (hXh.eigenvalues i : ℂ)) * star UX) * UX := by
            congr 2; exact hXh.spectral_theorem
        _ = (star UX * UX) * diagonal (fun i => (hXh.eigenvalues i : ℂ)) * (star UX * UX) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal (fun i => ((τ i ^ 2 : ℝ) : ℂ)) := by
            rw [hUhU, Matrix.one_mul, Matrix.mul_one]
            congr 1; ext i; norm_cast
            unfold τ singVal
            rw [sq, Real.mul_self_sqrt ((Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i)]
    have hkk : ((Yᴴ * Y) k k).re = τ k ^ 2 := by
      rw [hYY]; simp only [diagonal_apply_eq]; norm_cast
    have hsum : ((Yᴴ * Y) k k).re = ∑ j, Complex.normSq (Y j k) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [star_mul_self_eq, Complex.ofReal_re]
    linarith
  rw [← htr]
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  unfold traceAbsPow
  simp only [pow_one]
  refine Finset.sum_le_sum (fun k _ => ?_)
  rcases eq_or_lt_of_le (hτ_nn k) with h0 | hpos
  · have hsum0 : ∑ j, Complex.normSq (Y j k) = 0 := by rw [hY_col k, ← h0]; norm_num
    have hYj : ∀ j, Y j k = 0 := fun j => Complex.normSq_eq_zero.mp
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (Y j k)) |>.mp hsum0 j (Finset.mem_univ j))
    simp [hYj]; exact hτ_nn k
  · have hterm : ∀ j, 2 * τ k * (star (P j k) * Y j k).re ≤
        τ k ^ 2 * Complex.normSq (P j k) + Complex.normSq (Y j k) := by
      intro j
      have hns := Complex.normSq_nonneg ((τ k : ℂ) * P j k - Y j k)
      have hexp : Complex.normSq ((τ k : ℂ) * P j k - Y j k) =
          τ k ^ 2 * Complex.normSq (P j k) - 2 * τ k * (star (P j k) * Y j k).re +
            Complex.normSq (Y j k) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
          Complex.conj_im]
        ring
      linarith
    have hsum_ineq : 2 * τ k * ∑ j, (star (P j k) * Y j k).re ≤
        τ k ^ 2 * ∑ j, Complex.normSq (P j k) + ∑ j, Complex.normSq (Y j k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _ => hterm j)
    have hle2 : 2 * τ k * ∑ j, (star (P j k) * Y j k).re ≤ 2 * τ k ^ 2 := by
      have hP1 := hP_col k
      have hY1 := hY_col k
      nlinarith [sq_nonneg (τ k)]
    nlinarith

private lemma traceAbsPow_wMean_le {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    traceAbsPow (wMean w Z) 1 ≤ ∑ i, w i * traceAbsPow (Z i) 1 := by
  let W := wMean w Z
  have hWh := isHermitian_conjTranspose_mul_self W
  let U : Matrix n n ℂ := (hWh.eigenvectorUnitary : Matrix n n ℂ)
  have hUUh : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUhU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUunit : IsUnit U := Unitary.isUnit_coe
  let σ : n → ℝ := singVal W
  let dplus : n → ℂ := fun k => if σ k = 0 then 0 else ((σ k)⁻¹ : ℂ)
  let R : Matrix n n ℂ := W * U * diagonal dplus * star U
  have hUWU : star U * (Wᴴ * W) * U = diagonal (fun k => ((σ k ^ 2 : ℝ) : ℂ)) := by
    calc star U * (Wᴴ * W) * U
        = star U * (U * diagonal (fun k => (hWh.eigenvalues k : ℂ)) * star U) * U := by
          congr 2; exact hWh.spectral_theorem
      _ = (star U * U) * diagonal (fun k => (hWh.eigenvalues k : ℂ)) * (star U * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun k => ((σ k ^ 2 : ℝ) : ℂ)) := by
          rw [hUhU, Matrix.one_mul, Matrix.mul_one]
          congr 1; ext k; norm_cast
          unfold σ singVal
          rw [sq, Real.mul_self_sqrt ((Matrix.posSemidef_conjTranspose_mul_self W).eigenvalues_nonneg k)]
  have hRh : Rᴴ = U * diagonal dplus * star U * Wᴴ := by
    simp only [R, Matrix.conjTranspose_mul]
    have hdiag : (diagonal dplus)ᴴ = diagonal dplus := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.conjTranspose_apply, diagonal_apply_eq, dplus]
        split_ifs <;> simp
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
          Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    have hs1 : (star U)ᴴ = U := conjTranspose_conjTranspose U
    have hs2 : Uᴴ = star U := rfl
    rw [hs1, hs2, hdiag]
    simp only [Matrix.mul_assoc]
  have hR_contr : (1 - Rᴴ * R).PosSemidef := by
    have hRR : Rᴴ * R = U * diagonal (fun k => if σ k = 0 then (0 : ℂ) else 1) * star U := by
      rw [hRh]
      calc U * diagonal dplus * star U * Wᴴ * (W * U * diagonal dplus * star U)
          = U * (diagonal dplus * (star U * (Wᴴ * W) * U) * diagonal dplus) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal dplus * diagonal (fun k => ((σ k ^ 2 : ℝ) : ℂ)) * diagonal dplus) * star U := by
            rw [hUWU]
        _ = U * diagonal (fun k => if σ k = 0 then (0 : ℂ) else 1) * star U := by
            congr 2; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; ext k
            by_cases hk : σ k = 0
            · simp [dplus, hk]
            · simp [dplus, hk]; field_simp
    have h1RR : 1 - Rᴴ * R = U * diagonal (fun k => if σ k = 0 then (1 : ℂ) else 0) * star U := by
      rw [hRR]
      calc (1 : Matrix n n ℂ) - U * diagonal (fun k => if σ k = 0 then (0 : ℂ) else 1) * star U
          = U * (1 - diagonal (fun k => if σ k = 0 then (0 : ℂ) else 1)) * star U := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUh]
        _ = U * diagonal (fun k => if σ k = 0 then (1 : ℂ) else 0) * star U := by
            rw [one_sub_diagonal]
            congr 2; congr 1; ext k; split_ifs <;> norm_num
    rw [h1RR, hUunit.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]
    intro k
    rw [RCLike.nonneg_iff]
    split_ifs <;> simp
  have hRW : Rᴴ * W = absMat W := by
    rw [hRh]
    calc U * diagonal dplus * star U * Wᴴ * W
        = U * diagonal dplus * (star U * (Wᴴ * W) * (U * star U)) := by
          rw [hUUh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (diagonal dplus * (star U * (Wᴴ * W) * U)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal dplus * diagonal (fun k => ((σ k ^ 2 : ℝ) : ℂ))) * star U := by
          rw [hUWU]
      _ = U * diagonal (fun k => (σ k : ℂ)) * star U := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext k
          by_cases hk : σ k = 0
          · simp [dplus, hk]
          · simp [dplus, hk]; field_simp
      _ = absMat W := rfl
  have htr_abs : traceAbsPow W 1 = (trace (Rᴴ * W)).re := by
    rw [hRW]
    change ∑ k, σ k ^ 1 = (trace (U * diagonal (fun k => (σ k : ℂ)) * star U)).re
    rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp
  have htr_sum : (trace (Rᴴ * W)).re = ∑ i, w i * (trace (Rᴴ * Z i)).re := by
    have hsm : Rᴴ * W = ∑ i, (w i : ℂ) • (Rᴴ * Z i) := by
      simp only [W, wMean, Matrix.mul_sum, ← Matrix.mul_smul]
    rw [hsm, tr_wsum]
  rw [htr_abs, htr_sum]
  exact Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (trace_mul_le_traceAbsPow hR_contr) (le_of_lt (h.pos i)))

theorem solution {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z)
    (hH : (rePart (wMean w Z)).IsHermitian) :
    ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) ≤ logGap w Z ∧
      (trace (variance w Z)).re + frobSq (wMean w Z - posPart hH) ≤
        ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) ∧
      (posPart hH).PosSemidef ∧ (1 - posPart hH).PosDef ∧
      (∀ A : Matrix n n ℂ, A.PosSemidef → (1 - A).PosDef →
        (trace (variance w Z)).re + frobSq (wMean w Z - posPart hH) ≤
            ∑ i, w i * frobSq (Z i - A) ∧
          (∑ i, w i * frobSq (Z i - A) =
              (trace (variance w Z)).re + frobSq (wMean w Z - posPart hH) → A = posPart hH)) ∧
      frobSq (wMean w Z - posPart hH) = frobSq (negPart hH) + frobSq (imPart (wMean w Z)) ∧
      (∑ i, w i * frobSq (Z i - absMat (wMean w Z)) = logGap w Z ↔
        ∃ A : Matrix n n ℂ, A.PosSemidef ∧ ∀ i, Z i = A) ∧
      ((trace (variance w Z)).re + frobSq (wMean w Z - posPart hH) =
          ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) ↔ (wMean w Z).PosSemidef) := by
  have hW_contr : IsStrictContraction (wMean w Z) := one_sub_wMean_sq_posDef w Z h
  have h_conj6 : frobSq (wMean w Z - HuoTam2026.posPart hH) =
      frobSq (HuoTam2026.negPart hH) + frobSq (imPart (wMean w Z)) := by
    have hs : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp
    have hd : wMean w Z = rePart (wMean w Z) + Complex.I • imPart (wMean w Z) := by
      simp only [rePart, imPart, smul_smul, hs]
      module
    have h1 : rePart (wMean w Z) - HuoTam2026.posPart hH = -HuoTam2026.negPart hH := by
      have hsp := posPart_sub_negPart_eq hH
      have hsub : rePart (wMean w Z) - HuoTam2026.posPart hH =
          (HuoTam2026.posPart hH - HuoTam2026.negPart hH) - HuoTam2026.posPart hH :=
        congrArg (· - HuoTam2026.posPart hH) hsp.symm
      rw [hsub]; abel
    have h2 : wMean w Z - HuoTam2026.posPart hH =
        (rePart (wMean w Z) - HuoTam2026.posPart hH) + Complex.I • imPart (wMean w Z) := by
      have hsub : wMean w Z - HuoTam2026.posPart hH =
          (rePart (wMean w Z) + Complex.I • imPart (wMean w Z)) - HuoTam2026.posPart hH :=
        congrArg (· - HuoTam2026.posPart hH) hd
      rw [hsub]; abel
    rw [h2, frobSq_add_I _ _ ((isHermitian_rePart _).sub (ppPS hH).isHermitian) (isHermitian_imPart _), h1]
    simp only [frobSq, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h_conj5 : ∀ A : Matrix n n ℂ, A.PosSemidef → (1 - A).PosDef →
      (trace (variance w Z)).re + frobSq (wMean w Z - HuoTam2026.posPart hH) ≤
          ∑ i, w i * frobSq (Z i - A) ∧
        (∑ i, w i * frobSq (Z i - A) =
            (trace (variance w Z)).re + frobSq (wMean w Z - HuoTam2026.posPart hH) → A = HuoTam2026.posPart hH) := by
    intro A hA _
    rw [frob_identity w Z h A, h_conj6]
    have hs : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp
    have hd : wMean w Z = rePart (wMean w Z) + Complex.I • imPart (wMean w Z) := by
      simp only [rePart, imPart, smul_smul, hs]; module
    have hWA : frobSq (wMean w Z - A) =
        frobSq (rePart (wMean w Z) - A) + frobSq (imPart (wMean w Z)) := by
      have h2 : wMean w Z - A = (rePart (wMean w Z) - A) + Complex.I • imPart (wMean w Z) := by
        conv_lhs => rw [hd]
        abel
      rw [h2]
      exact frobSq_add_I _ _ (hH.sub hA.isHermitian) (isHermitian_imPart _)
    rw [hWA]
    obtain ⟨hle, heq⟩ := frobSq_sub_min_posPart hH hA
    constructor
    · linarith
    · intro hsum
      apply heq
      linarith
  have h_conj2 : (trace (variance w Z)).re + frobSq (wMean w Z - HuoTam2026.posPart hH) ≤
      ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) :=
    (h_conj5 (absMat (wMean w Z)) (absMat_posSemidef _) (one_sub_absMat_posDef hW_contr)).1
  have h_conj8 : (trace (variance w Z)).re + frobSq (wMean w Z - HuoTam2026.posPart hH) =
      ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) ↔ (wMean w Z).PosSemidef := by
    constructor
    · intro heq
      have habs_eq : absMat (wMean w Z) = HuoTam2026.posPart hH :=
        (h_conj5 (absMat (wMean w Z)) (absMat_posSemidef _) (one_sub_absMat_posDef hW_contr)).2
          heq.symm
      have hfrob_abs : frobSq (absMat (wMean w Z)) = frobSq (wMean w Z) := by
        unfold frobSq
        have ha_herm : (absMat (wMean w Z))ᴴ = absMat (wMean w Z) :=
          (absMat_posSemidef _).isHermitian.eq
        rw [ha_herm, absMat_sq_eq]
      have hfrob_W : frobSq (wMean w Z) =
          frobSq (rePart (wMean w Z)) + frobSq (imPart (wMean w Z)) := by
        have hs : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp
        have hd : wMean w Z = rePart (wMean w Z) + Complex.I • imPart (wMean w Z) := by
          simp only [rePart, imPart, smul_smul, hs]; module
        conv_lhs => rw [hd]
        exact frobSq_add_I _ _ hH (isHermitian_imPart _)
      have hfrob_re : frobSq (rePart (wMean w Z)) =
          frobSq (HuoTam2026.posPart hH) + frobSq (HuoTam2026.negPart hH) := by
        have hsp := posPart_sub_negPart_eq hH
        conv_lhs => rw [← hsp]
        rw [frobSq_expand]
        have hph : (HuoTam2026.posPart hH)ᴴ = HuoTam2026.posPart hH := (ppPS hH).isHermitian.eq
        have hnh : (HuoTam2026.negPart hH)ᴴ = HuoTam2026.negPart hH := (negPart_posSemidef hH).isHermitian.eq
        have htr : (HuoTam2026.negPart hH)ᴴ * HuoTam2026.posPart hH = 0 := by
          rw [hnh]
          have := congrArg Matrix.conjTranspose (posPart_mul_negPart_eq_zero hH)
          simpa [Matrix.conjTranspose_mul, hph, hnh] using this
        rw [htr, Matrix.trace_zero, Complex.zero_re]
        simp only [frobSq]
        ring
      have hzero : frobSq (HuoTam2026.negPart hH) + frobSq (imPart (wMean w Z)) = 0 := by
        linarith [hfrob_abs, hfrob_W, hfrob_re,
          show frobSq (absMat (wMean w Z)) = frobSq (HuoTam2026.posPart hH) from by rw [habs_eq]]
      have hneg0 : HuoTam2026.negPart hH = 0 := (frobSq_eq_zero_iff _).mp
        (by linarith [frobSq_nonneg (HuoTam2026.negPart hH), frobSq_nonneg (imPart (wMean w Z))])
      have him0 : imPart (wMean w Z) = 0 := (frobSq_eq_zero_iff _).mp
        (by linarith [frobSq_nonneg (HuoTam2026.negPart hH), frobSq_nonneg (imPart (wMean w Z))])
      have hW_eq : wMean w Z = HuoTam2026.posPart hH := by
        have hs : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp
        have hd : wMean w Z = rePart (wMean w Z) + Complex.I • imPart (wMean w Z) := by
          simp only [rePart, imPart, smul_smul, hs]; module
        have hsp := posPart_sub_negPart_eq hH
        conv_lhs => rw [hd, him0, smul_zero, add_zero, ← hsp, hneg0, sub_zero]
      rw [hW_eq]
      exact ppPS hH
    · intro hWpsd
      rw [frob_identity w Z h (absMat (wMean w Z)), absMat_eq_self_of_posSemidef hWpsd, sub_self]
      have him0 : imPart (wMean w Z) = 0 := by
        simp [imPart, hWpsd.isHermitian.eq]
      have hre : rePart (wMean w Z) = wMean w Z := by
        simp only [rePart, hWpsd.isHermitian.eq]
        rw [← two_smul ℂ (wMean w Z), smul_smul]; norm_num
      have hneg0 : HuoTam2026.negPart hH = 0 := by
        have hHpsd : (rePart (wMean w Z)).PosSemidef := by rw [hre]; exact hWpsd
        simp only [HuoTam2026.negPart, Unitary.conjStarAlgAut_apply]
        have hdiag : diagonal (fun k => ((max (-hH.eigenvalues k) 0 : ℝ) : ℂ)) = 0 := by
          ext i j; by_cases hij : i = j
          · subst hij
            simp only [diagonal_apply_eq, Matrix.zero_apply]
            have hk := hHpsd.eigenvalues_nonneg i
            simp [max_eq_right (neg_nonpos.mpr hk)]
          · simp [hij]
        rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
      have hzero : frobSq (0 : Matrix n n ℂ) = 0 := by simp [frobSq]
      rw [h_conj6, hneg0, him0, hzero, add_zero]
  have h_chain_step : ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) ≤
      detGap w Z + 2 * termF w Z + 2 * termG w Z := by
    rw [frob_identity w Z h (absMat (wMean w Z))]
    have hV_le_D : (trace (variance w Z)).re ≤ detGap w Z := by
      have hdgb := HuoTam2026.det_gap_bounds w Z h
      linarith
    have hfrob_le : frobSq (wMean w Z - absMat (wMean w Z)) ≤ 2 * termF w Z := by
      have h1 := frobSq_sub_absMat_le hW_contr
      have h2 := traceAbsPow_wMean_le w Z h
      have htrW : (trace (wMean w Z)).re = ∑ i, w i * (trace (Z i)).re := by
        unfold wMean
        rw [← tr_wsum]
      have h3 : traceAbsPow (wMean w Z) 1 - (trace (wMean w Z)).re ≤ termF w Z := by
        unfold termF
        simp only [mul_sub, Finset.sum_sub_distrib]
        linarith
      linarith
    have hG_nn : 0 ≤ termG w Z := frobSq_nonneg _
    linarith
  have hmq := HuoTam2026.main_quantitative_bound w Z h
  have h_conj1 : ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) ≤ logGap w Z :=
    le_trans h_chain_step hmq.1
  have h_conj7 : ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) = logGap w Z ↔
      ∃ A : Matrix n n ℂ, A.PosSemidef ∧ ∀ i, Z i = A := by
    constructor
    · intro heq
      have hsqueeze : logGap w Z = detGap w Z + 2 * termF w Z + 2 * termG w Z :=
        le_antisymm (by linarith) hmq.1
      exact hmq.2.2.1.mp hsqueeze
    · rintro ⟨A, hA_psd, hZ_eq⟩
      have hW_eq : wMean w Z = A := by
        unfold wMean
        simp_rw [hZ_eq, ← Finset.sum_smul]
        have hsum1 : (∑ i : Fin m, (w i : ℂ)) = 1 := by exact_mod_cast h.sum_one
        rw [hsum1, one_smul]
      have hlhs : ∑ i, w i * frobSq (Z i - absMat (wMean w Z)) = 0 := by
        simp_rw [hZ_eq, hW_eq, absMat_eq_self_of_posSemidef hA_psd, sub_self]
        simp [frobSq]
      have hrhs_eq : logGap w Z = detGap w Z + 2 * termF w Z + 2 * termG w Z :=
        hmq.2.2.1.mpr ⟨A, hA_psd, hZ_eq⟩
      have hV0 : variance w Z = 0 := by
        rw [variance_eq_sum w Z h]
        simp [hZ_eq, hW_eq]
      have hD0 : detGap w Z = 0 := by
        unfold detGap detIQ qSim
        rw [hV0, Matrix.mul_zero, sub_zero, Matrix.det_one]
        simp
      have hF0 : termF w Z = 0 := by
        unfold termF
        have htrA : traceAbsPow A 1 = (trace A).re := by
          have habs : absMat A = A := absMat_eq_self_of_posSemidef hA_psd
          have h1 : traceAbsPow A 1 = (trace (absMat A)).re := by
            unfold traceAbsPow absMat
            simp only [pow_one, Unitary.conjStarAlgAut_apply]
            have hUhU' : star ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix n n ℂ) *
                ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix n n ℂ) = 1 :=
              Unitary.coe_star_mul_self _
            rw [Matrix.trace_mul_cycle, hUhU', Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
            simp
          rw [h1, habs]
        simp [hZ_eq, htrA]
      have hG0 : termG w Z = 0 := by
        unfold termG
        rw [hW_eq]
        have : imPart A = 0 := by simp [imPart, hA_psd.isHermitian.eq]
        rw [this]; simp [frobSq]
      linarith
  exact ⟨h_conj1, h_conj2, ppPS hH, one_sub_posPart_posDef hW_contr hH,
    h_conj5, h_conj6, h_conj7, h_conj8⟩
