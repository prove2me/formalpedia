-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.exists_mem_stabilizer_toZModPow_degreeComponent_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:10:52.803867+00:00
-- url     : https://prove2.me/submissions/61c9e2e7-8618-46f5-a982-f172735e7aa5

import Mathlib
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
import Theorems.hex_1c.hex_33.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_toZModPow_degreeComponent_pow_ne_zero
import Theorems.hex_49.hex_b2.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_pow_mem_fixingSubgroup
import Theorems.hex_82.hex_99.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_prime_liesOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
variable {K : FiniteSubfield} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.1))
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution (q : Nat.Primes) :
    ∃ n, ∀ P : Ideal (𝓞 ℚ̄), P.IsPrime → P.comap (ringOfIntegersIncl K.1) = v.asIdeal →
      ∃ σ ∈ MulAction.stabilizer Gal(ℚ̄/ℚ) P, σ ∈ K.1.fixingSubgroup ∧
        PadicInt.toZModPow n (Multiplicative.toAdd (degreeComponent q σ)) ≠ 0 := by
  obtain ⟨p, hp, hover⟩ := exists_prime_liesOver v
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc, hcK⟩ := exists_pow_mem_fixingSubgroup K
  obtain ⟨n, hn⟩ := exists_toZModPow_degreeComponent_pow_ne_zero q p hc
  refine ⟨n, fun P hPp hPv => ?_⟩
  have := hover P hPv
  obtain ⟨σ, hσP, hσ⟩ := hn P
  exact ⟨σ ^ c, Subgroup.pow_mem _ hσP c, hcK σ, hσ⟩
end GroundTheory.ProfCoh.CyclotomicLayer
