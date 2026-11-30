-- Prove2me | solution 1 for Hadamard.General.canonicalProductZeroSetMultiplicityRank_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:40.754884+00:00
-- url     : https://prove2.me/submissions/1a834a87-3f3b-493f-a195-4ee39473e40e

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_b7.hex_b9.Thm_Hadamard_General_summable_inv_norm_pow_zWithMultiplicity
import Theorems.hex_d0.hex_a2.Thm_Hadamard_OrderOne_differentiable_tprod_weierstrass_E_of_summable_inv_norm_pow


set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General
namespace Hadamard.General
theorem _root_.solution
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) :
    Differentiable ℂ (canonicalProductZeroSetMultiplicityRank Z p) := by
  -- Lift `h_z_ne_zero` to the sigma type.
  have hz0 : ∀ i : Z.ZeroWithMultiplicity, Z.zWithMultiplicity i ≠ 0 := by
    intro i
    exact h_z_ne_zero i.1
  -- Lift summability to the sigma type.
  have hsum' :
      Summable (fun i : Z.ZeroWithMultiplicity =>
        (1 : ℝ) / ‖Z.zWithMultiplicity i‖ ^ (p + 1)) :=
    summable_inv_norm_pow_zWithMultiplicity (f := f) (Z := Z) (p := p) hsum
  -- Invoke the library's rank-`p` locally-uniform product / differentiability.
  exact
    Hadamard.OrderOne.differentiable_tprod_weierstrass_E_of_summable_inv_norm_pow
      (z := Z.zWithMultiplicity) (p := p) hz0 hsum'
end Hadamard.General
