-- Prove2me | solution 1 for Formalism.MainNotions.N.CuspidalLatticeIdempotents.cubic_bound_twenty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:20:31.390896+00:00
-- url     : https://prove2.me/submissions/587cf9d4-0ffb-4aeb-82f0-7d290c388ccc

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_01.hex_3f.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropositionOneCentralCount
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_19.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesOverLiterature_RayPrimeCountAllToSquarefree
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CuspidalLatticeIdempotents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open scoped ComplexOrder
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace Formalism.MainNotions.N.CuspidalLatticeIdempotents
theorem _root_.solution (N y : ℝ) (hN : 1 ≤ N) (hy : 1 ≤ y) :
    (3 * N + 1) * (1 + 2 * N ^ 2 * (y + 1)) ≤ 20 * N ^ 3 * y := by
  have ha : 3 * N + 1 ≤ 4 * N := by linarith
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have hNy : N ^ 2 ≤ N ^ 2 * y := le_mul_of_one_le_right (by positivity) hy
  have hb : 1 + 2 * N ^ 2 * (y + 1) ≤ 5 * (N ^ 2 * y) := by nlinarith
  calc (3 * N + 1) * (1 + 2 * N ^ 2 * (y + 1)) ≤ (4 * N) * (5 * (N ^ 2 * y)) :=
        mul_le_mul ha hb (by positivity) (by positivity)
    _ = 20 * N ^ 3 * y := by ring
end Formalism.MainNotions.N.CuspidalLatticeIdempotents
