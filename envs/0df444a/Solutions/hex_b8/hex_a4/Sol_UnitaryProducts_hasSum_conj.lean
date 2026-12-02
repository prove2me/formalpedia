-- Prove2me | solution 1 for UnitaryProducts.hasSum_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:18:59.045122+00:00
-- url     : https://prove2.me/submissions/4ca507a7-0d0e-4a15-90b8-865bbc29f12a

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Theorems.hex_4a.hex_c4.Thm_UnitaryProducts_summable_norm_conj_terms
public import Theorems.hex_4b.hex_a6.Thm_UnitaryProducts_conj_eq_tsum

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
    HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹ * (τ : ℂ) ^ n) • (((I • adL H) ^ n) E))
      (evol H (-τ) * E * evol H τ) := by
  rw [conj_eq_tsum H E τ]
  exact (summable_norm_conj_terms H E τ).of_norm.hasSum
end UnitaryProducts
