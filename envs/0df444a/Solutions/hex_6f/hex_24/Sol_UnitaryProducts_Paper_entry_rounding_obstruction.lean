-- Prove2me | solution 1 for UnitaryProducts.Paper.entry_rounding_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:09:02.12683+00:00
-- url     : https://prove2.me/submissions/a0f183ad-4d03-43d3-a95e-f4db9d10d139

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_97.hex_11.Def_UnitaryProducts_Approximation_EntryRounding
section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex
noncomputable section
namespace UnitaryProducts.Paper
private theorem evol_diagonal {d : ℕ} (v : Fin d → ℂ) (u : ℝ) :
    UnitaryProducts.evol (Matrix.diagonal v) u =
      Matrix.diagonal (fun i ↦ Complex.exp ((u : ℂ) * (-I * v i))) := by
  rw [UnitaryProducts.evol, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul]
private theorem norm_exp_I_mul_sub_exp_I_mul (x y : ℝ) :
    ‖Complex.exp (I * x) - Complex.exp (I * y)‖ = 2 * |Real.sin ((x - y) / 2)| := by
  have h : Complex.exp (I * x) - Complex.exp (I * y) =
      Complex.exp (I * y) * (Complex.exp (I * ↑(x - y)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution (a b T : ℝ) :
    ‖UnitaryProducts.evol (Matrix.diagonal ![(a : ℂ), -(a : ℂ)]) T -
        UnitaryProducts.evol (Matrix.diagonal ![(b : ℂ), -(b : ℂ)]) T‖ =
      2 * |Real.sin (T * (a - b) / 2)| := by
  -- Step 2: the entries e^{-iTa} - e^{-iTb} and e^{iTa} - e^{iTb} both have modulus
  -- 2|sin(T(a-b)/2)| (two-phase distance; sin is odd for the first).
  have e0 : ‖Complex.exp ((T : ℂ) * (-I * a)) - Complex.exp ((T : ℂ) * (-I * b))‖ =
      2 * |Real.sin (T * (a - b) / 2)| := by
    have h1 : (T : ℂ) * (-I * a) = I * ↑(-(T * a)) := by push_cast; ring
    have h2 : (T : ℂ) * (-I * b) = I * ↑(-(T * b)) := by push_cast; ring
    rw [h1, h2, norm_exp_I_mul_sub_exp_I_mul,
      show (-(T * a) - -(T * b)) / 2 = -(T * (a - b) / 2) by ring, Real.sin_neg, abs_neg]
  have e1 : ‖Complex.exp ((T : ℂ) * (-I * -(a : ℂ))) - Complex.exp ((T : ℂ) * (-I * -(b : ℂ)))‖ =
      2 * |Real.sin (T * (a - b) / 2)| := by
    have h1 : (T : ℂ) * (-I * -(a : ℂ)) = I * ↑(T * a) := by push_cast; ring
    have h2 : (T : ℂ) * (-I * -(b : ℂ)) = I * ↑(T * b) := by push_cast; ring
    rw [h1, h2, norm_exp_I_mul_sub_exp_I_mul, show (T * a - T * b) / 2 = T * (a - b) / 2 by ring]
  -- Steps 1 and 3: the difference of the evolutions is diagonal, and the ℓ² operator norm of a
  -- diagonal matrix is the sup norm of its diagonal.
  rw [evol_diagonal, evol_diagonal, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  have hentry : ∀ i : Fin 2,
      ‖Complex.exp ((T : ℂ) * (-I * ![(a : ℂ), -(a : ℂ)] i)) -
          Complex.exp ((T : ℂ) * (-I * ![(b : ℂ), -(b : ℂ)] i))‖ =
        2 * |Real.sin (T * (a - b) / 2)| := by
    -- The two diagonal entries `i = 0, 1` of the 2 × 2 matrix, proved above as `e0` and `e1`.
    intro i; fin_cases i; exacts [e0, e1]
  -- Both entries have the same modulus, so the sup norm equals it.
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (hentry i).le) ?_
  exact (hentry 0).symm.le.trans (norm_le_pi_norm (fun i : Fin 2 ↦
    Complex.exp ((T : ℂ) * (-I * ![(a : ℂ), -(a : ℂ)] i)) -
      Complex.exp ((T : ℂ) * (-I * ![(b : ℂ), -(b : ℂ)] i))) 0)
end UnitaryProducts.Paper
