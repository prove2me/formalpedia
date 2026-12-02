-- Prove2me | solution 1 for UnitaryProducts.summable_norm_conj_terms
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:14:35.430154+00:00
-- url     : https://prove2.me/submissions/83000b1d-3a97-4391-b23a-2e117f35bac5

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution [NeZero d] (H E : 𝕄) (τ : ℝ) :
    Summable (fun n : ℕ ↦ ‖((Nat.factorial n : ℂ)⁻¹ * (τ : ℂ) ^ n) • (((I • adL H) ^ n) E)‖) := by
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial (|τ| * ‖I • adL H‖)).mul_right ‖E‖)
  have hv : ‖((I • adL H) ^ n) E‖ ≤ ‖I • adL H‖ ^ n * ‖E‖ :=
    (((I • adL H) ^ n).le_opNorm E).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le _ n) (norm_nonneg E))
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by rw [mul_pow]; ring)
end UnitaryProducts
