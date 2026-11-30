-- Prove2me | solution 1 for Hadamard.General.canonicalProductZeroSetMultiplicityRank_eq_tprod_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:38.800876+00:00
-- url     : https://prove2.me/submissions/d1b805ae-cb8c-43a5-899e-eefca2e40ea0

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_36.hex_07.Thm_Hadamard_General_tprod_sigma_weierstrass_E_eq_tprod_pow_generic

set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General
namespace Hadamard.General
theorem _root_.solution
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum :
      Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (s : ℂ) :
    canonicalProductZeroSetMultiplicityRank Z p s =
      ∏' ρ : Z.Zero, weierstrass_E p (s / Z.z ρ) ^ Z.mult ρ := by
  -- Apply the generic version to `ι := Z.Zero`, `z := Z.z`, `m := Z.mult`.
  -- The LHS of the generic result is `∏' j : Σ ρ, Fin (Z.mult ρ), E_p(s/Z.z j.1)`,
  -- which equals `canonicalProductZeroSetMultiplicityRank Z p s` by definition.
  exact tprod_sigma_weierstrass_E_eq_tprod_pow_generic
    (z := Z.z) (m := Z.mult) (p := p) h_z_ne_zero hsum s
end Hadamard.General
