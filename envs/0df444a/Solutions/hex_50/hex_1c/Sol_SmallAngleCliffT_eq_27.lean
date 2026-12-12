-- Prove2me | solution 1 for SmallAngleCliffT.eq_27
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T09:57:28.042958+00:00
-- url     : https://prove2.me/submissions/0eef07c5-5ccc-4a13-b1c8-e51a0271478d

import Mathlib
import Definitions.hex_bd.hex_b0.Def_SmallAngleCliffT_Basic
import Definitions.hex_48.hex_a3.Def_SmallAngleCliffT_Coefficients

set_option autoImplicit false
namespace SmallAngleCliffT

open Matrix
open scoped ComplexConjugate

private theorem lcc_exp (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem lcc_exp_neg (t : ℝ) :
    Complex.exp (-((t : ℂ) * Complex.I)) =
      (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
  rw [← neg_mul, ← Complex.ofReal_neg, lcc_exp, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem lcc_su22 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := U
    M 1 1 = conj (M 0 0) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  change M 1 1 = _
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp U.property)
  have hright : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    !![M 1 1, -M 0 1; -M 1 0, M 0 0]
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact hU.2
  have hleft : B * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      first | linear_combination hdet | ring
  have hB : B = Mᴴ := calc
    B = B * (M * Mᴴ) := by rw [hright, mul_one]
    _ = Mᴴ := by rw [← mul_assoc, hleft, one_mul]
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hB

private theorem lcc_mul_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem lcc_rotate (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    rotChannel t ρ =
      (Real.cos t : ℂ)^2 • ρ +
      (Real.sin t : ℂ)^2 • (pauliZ * ρ * pauliZ) +
      ((Real.sin t : ℂ) * (Real.cos t : ℂ) * Complex.I) • (pauliZ * ρ - ρ * pauliZ) := by
  ext i j
  have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hidx i with rfl | rfl <;> rcases hidx j with rfl | rfl <;>
    simp only [rotChannel, rotZ, pauliZ, lcc_mul_apply, lcc_exp, lcc_exp_neg,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      cons_val_zero, cons_val_one, Complex.star_def, map_add, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I, map_zero, zero_mul, mul_zero,
      one_mul, mul_one, zero_add, add_zero, mul_neg, neg_mul, sub_zero] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem lcc_twirl (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (r t : ℝ)
    (ht : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    twirl U ρ =
      (r : ℂ)^2 • rotChannel t ρ +
      ((1 - (r : ℂ)^2) / 2) • (pauliX * ρ * pauliX + pauliY * ρ * pauliY) := by
  have hd := lcc_su22 U
  dsimp only at hd
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp U.property)
  have hunit := Matrix.mem_unitaryGroup_iff.mp hU.1
  change (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 at hunit
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hunit
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) hunit
  have hc : (Real.sin t : ℂ)^2 + (Real.cos t : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  have ha : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
       conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = (r : ℂ)^2 := by
    rw [ht, lcc_exp]
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    linear_combination -(r : ℂ)^2 * (Real.sin t : ℂ)^2 * Complex.I_sq +
      (r : ℂ)^2 * hc
  have hb : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
       conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 - (r : ℂ)^2 := by
    simp only [lcc_mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, ha] at h00
    linear_combination h00
  have he : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
       conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 - (r : ℂ)^2 := by
    simp only [lcc_mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, hd, Complex.conj_conj, mul_comm (conj _) _, ha] at h11
    linear_combination h11
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Complex.I_sq, neg_one_mul]
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 by decide, pow_add, hI4, Complex.I_sq, one_mul]
  simp only [twirl, twirlSet, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Matrix.conjTranspose_one, one_mul, mul_one, add_zero]
  ext i j
  have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hidx i with rfl | rfl <;> rcases hidx j with rfl | rfl <;>
    simp only [twirl, twirlSet, rotChannel, rotZ, gateS, gateSdag, pauliX, pauliY, pauliZ,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, lcc_mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      cons_val_zero, cons_val_one, Complex.star_def, hd, Complex.conj_conj,
      map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      map_zero, map_one, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero,
      mul_neg, neg_mul, sub_zero, ht, lcc_exp, lcc_exp_neg] <;>
    ring_nf <;> simp only [Complex.I_sq, hI3, hI4, hI6] <;>
    first | (ring; done) | (linear_combination (ρ 1 1) * hb; done) | linear_combination (ρ 0 0) * he

end SmallAngleCliffT

namespace SmallAngleCliffT

/-- Eq. (27) with Eqs. (28)–(31) (arXiv:2605.31544v2, Section IV B 1, pp. 9–10). Let `U_i`,
`i ∈ ι` finite, be `SU(2)` unitaries with top-left entries `u_i = r_i e^{iφ_i}` (`r_i ≥ 0`), and let
`c_i` be real coefficients whose cross-term coefficient `c_×` (Eq. (31)) vanishes. Then for every
real `θ` and every `2 × 2` complex matrix `ρ`,
`Z_θ(ρ) = Σ_i c_i T_{U_i}(ρ) + c_I ρ + c_X XρX + c_Y YρY + c_Z ZρZ`
with `c_I`, `c_X = c_Y`, `c_Z` given by Eqs. (28)–(30). -/
theorem _root_.solution {ι : Type*} [Fintype ι] (θ : ℝ) (U : ι → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (r φ c : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hU : ∀ i, (U i : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (r i : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I))
    (hcross : lccCCross θ r φ c = 0) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    rotChannel θ ρ =
      (∑ i, (c i : ℂ) • twirl (U i) ρ) + (lccCI θ r φ c : ℂ) • ρ +
        (lccCX r c : ℂ) • (pauliX * ρ * pauliX) + (lccCX r c : ℂ) • (pauliY * ρ * pauliY) +
        (lccCZ θ r φ c : ℂ) • (pauliZ * ρ * pauliZ) := by
  classical
  have hPhase : ∑ i, (c i : ℂ) * ((r i : ℂ)^2 *
      ((Real.sin (φ i) : ℂ) * (Real.cos (φ i) : ℂ) * Complex.I)) =
      (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * Complex.I := by
    unfold lccCCross at hcross
    simp only [Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hcross
    have hterms (i : ι) :
        (c i : ℂ) * Complex.I * ((r i : ℂ) ^ 2 *
          (2 * (Real.sin (φ i) : ℂ) * (Real.cos (φ i) : ℂ))) / 2 =
          (c i : ℂ) * ((r i : ℂ)^2 *
            ((Real.sin (φ i) : ℂ) * (Real.cos (φ i) : ℂ) * Complex.I)) := by ring
    have hθ : Complex.I * (2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) / 2 =
        (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * Complex.I := by ring
    simpa only [hterms, hθ, sub_eq_zero] using hcross
  conv_lhs => rw [lcc_rotate]
  simp only [lcc_twirl _ _ _ (hU _), lcc_rotate, smul_add, smul_smul,
    Finset.sum_add_distrib, ← Finset.sum_smul]
  unfold lccCI lccCX lccCZ
  push_cast
  have hp := hPhase
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos]
  rw [hp]
  have hNeg : (∑ i, (c i : ℂ) * ((1 - (r i : ℂ)^2) / 2)) =
      -(∑ i, (c i : ℂ) * (((r i : ℂ)^2 - 1) / 2)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hNeg]
  simp only [mul_assoc]
  module


end SmallAngleCliffT
