-- Prove2me | solution 1 for HKOT23.hermitian_dyadic_rounding
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T12:14:01.911611+00:00
-- url     : https://prove2.me/submissions/a995ec9c-697e-4242-b012-27a746b8c49e

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Theorems.hex_24.hex_8a.Thm_HKOT23_BHH_hermitian_operatorNorm_le_row_sum

set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator
open Classical in
theorem solution
    {d : ℕ} (hd : 0 < d) (f : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) :
    let s : ℝ := (2:ℝ)^f
    let chop (x : ℝ) : ℤ := if x < 0 then -⌊s*(-x)⌋ else ⌊s*x⌋
    let G : Section5IntegerMatrix d :=
      ⟨fun i j => chop (A i j).re, fun i j => chop (A i j).im⟩
    let B : Matrix (Fin d) (Fin d) ℂ := ((2:ℂ)^f)⁻¹ • G.toRational.toComplex
    B.IsHermitian ∧ ‖B-A‖ ≤ 2*(d:ℝ)/s := by
  classical
  intro s chop G B
  have hs : 0 < s := by dsimp [s]; positivity
  have hodd (x : ℝ) : chop (-x) = -chop x := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have hnx : ¬ -x < 0 := by linarith
      simp only [chop, if_neg hnx, if_pos hx, neg_neg]
    · subst x
      simp [chop]
    · have hnx : -x < 0 := by linarith
      simp only [chop, if_pos hnx, if_neg (not_lt_of_ge hx.le), neg_neg]
  have hfloor (x : ℝ) : |(⌊s*x⌋:ℝ)/s - x| ≤ 1/s := by
    have hl : (⌊s*x⌋:ℝ)/s ≤ x := (div_le_iff₀ hs).2 (by
      simpa only [mul_comm] using Int.floor_le (s*x))
    have hu : x ≤ (⌊s*x⌋:ℝ)/s + 1/s := by
      rw [← add_div]
      exact (le_div_iff₀ hs).2 (by simpa only [mul_comm] using (Int.lt_floor_add_one (s*x)).le)
    rw [abs_le]
    constructor
    · linarith
    · linarith [show (0:ℝ) ≤ 1/s by positivity]
  have hchop (x : ℝ) : |(chop x:ℝ)/s - x| ≤ 1/s := by
    by_cases hx : x < 0
    · simp only [chop, if_pos hx, Int.cast_neg]
      rw [show -(⌊s*(-x)⌋:ℝ)/s - x = -((⌊s*(-x)⌋:ℝ)/s - (-x)) by ring, abs_neg]
      exact hfloor (-x)
    · simpa only [chop, if_neg hx] using hfloor x
  have hB (i j : Fin d) :
      B i j = (((chop (A i j).re:ℝ)/s:ℝ):ℂ) + (((chop (A i j).im:ℝ)/s:ℝ):ℂ)*Complex.I := by
    simp [B,G,s,Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex,
      Matrix.smul_apply,Complex.ofReal_div,div_eq_mul_inv]
    <;> ring
  have hentry (i j : Fin d) : star (A j i) = A i j := by
    exact congrFun (congrFun hA i) j
  have hreal (i j : Fin d) : (A j i).re = (A i j).re := by
    simpa using congrArg Complex.re (hentry i j)
  have himag (i j : Fin d) : -(A j i).im = (A i j).im := by
    simpa using congrArg Complex.im (hentry i j)
  have hHerm : B.IsHermitian := by
    change B.conjTranspose = B
    funext i j
    rw [Matrix.conjTranspose_apply, hB, hB]
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        sub_zero, add_zero, hreal i j]
    · have hi : chop (A i j).im = -chop (A j i).im := by
        rw [← himag i j, hodd]
      simp [hi, neg_div]
  refine ⟨hHerm,?_⟩
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  apply HKOT23.BHH.hermitian_operatorNorm_le_row_sum _ (hHerm.sub hA) _ (by positivity)
  intro i
  have hrow (j : Fin d) : ‖(B-A) i j‖ ≤ 1/s+1/s := by
    let r : ℝ := (chop (A i j).re:ℝ)/s
    let t : ℝ := (chop (A i j).im:ℝ)/s
    have hexp : (B-A) i j = ((r-(A i j).re:ℝ):ℂ) + ((t-(A i j).im:ℝ):ℂ)*Complex.I := by
      rw [Matrix.sub_apply, hB]
      apply Complex.ext <;> simp [r,t]
    rw [hexp]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (hchop (A i j).re) (hchop (A i j).im))
  calc
    _ ≤ ∑ _ : Fin d, (1/s+1/s) := Finset.sum_le_sum (fun j _ => hrow j)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
