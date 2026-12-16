-- Prove2me | solution 1 for GlobalTheory.RankTwoTorsion.ptorsion_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:19:25.259576+00:00
-- url     : https://prove2.me/submissions/1d36786a-02c9-4417-948e-96914fbfd9b1

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLiftNumberFieldModuleStatement
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCountLogConcavePrimePowersStatement
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCountMultiplicativePrimePowersStatement
import Definitions.hex_9d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogConcaveMultiplicativeGrowthBoundStatement
import Definitions.hex_39.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTwoGeneratorsModPrimeStatement
import Definitions.hex_dd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTwoGeneratorsGlobalStatement
import Definitions.hex_41.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBasisRelationsDivisibleStatement
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RankTwoTorsion
namespace GlobalTheory.RankTwoTorsion
theorem _root_.solution (F : Type) [Field F] [NumberField F] (M : Type) [AddCommGroup M] [Module (𝓞 F) M]
    (N : ℕ) (𝔭 : Ideal (𝓞 F)) (hN𝔭 : (N : 𝓞 F) ∈ 𝔭) (n : ℕ) (x : M) (hx : ∀ a ∈ 𝔭 ^ n, a • x = 0) :
    (N ^ n) • x = 0 := by
  have := hx _ (Ideal.pow_mem_pow hN𝔭 n)
  rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at this
end GlobalTheory.RankTwoTorsion
