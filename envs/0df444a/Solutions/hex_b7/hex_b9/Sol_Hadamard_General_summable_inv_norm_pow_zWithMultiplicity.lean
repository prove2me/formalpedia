-- Prove2me | solution 1 for Hadamard.General.summable_inv_norm_pow_zWithMultiplicity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:57:07.388018+00:00
-- url     : https://prove2.me/submissions/a7b68a24-1f55-4b07-b5b9-2b1f76e0edcf

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization

set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General
namespace Hadamard.General
theorem _root_.solution
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1))) :
    Summable
      (fun i : Z.ZeroWithMultiplicity =>
        (1 : ℝ) / ‖Z.zWithMultiplicity i‖ ^ (p + 1)) := by
  classical
  -- Sigma-summability from summability of row sums plus nonneg entries.
  have hnonneg : ∀ i : Z.ZeroWithMultiplicity,
      0 ≤ (1 : ℝ) / ‖Z.zWithMultiplicity i‖ ^ (p + 1) := by
    intro i; positivity
  refine (summable_sigma_of_nonneg hnonneg).2 ?_
  refine ⟨fun _ => summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
  -- Target: `Summable (fun ρ => ∑' k, 1/‖Z.z ρ‖^(p+1))`.
  -- Each inner tsum is `(mult ρ : ℝ) * (1/‖Z.z ρ‖^(p+1)) = Z.mult ρ / ‖Z.z ρ‖^(p+1)`.
  refine hsum.congr (fun ρ => ?_)
  -- The sigma entries at `⟨ρ, k⟩` are by definition just `Z.z ρ`, so the tsum over
  -- `Fin (Z.mult ρ)` of a constant equals `(mult ρ : ℝ) * constant`.
  calc
    (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)
        = (Z.mult ρ : ℝ) * ((1 : ℝ) / ‖Z.z ρ‖ ^ (p + 1)) := by
          rw [mul_one_div]
      _ = ∑ _k : Fin (Z.mult ρ), (1 : ℝ) / ‖Z.z ρ‖ ^ (p + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑' k : Fin (Z.mult ρ), (1 : ℝ) / ‖Z.zWithMultiplicity ⟨ρ, k⟩‖ ^ (p + 1) := by
          rw [tsum_fintype]
          rfl
end Hadamard.General
