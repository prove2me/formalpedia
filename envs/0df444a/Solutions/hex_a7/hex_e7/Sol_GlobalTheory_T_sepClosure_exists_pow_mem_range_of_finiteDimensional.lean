-- Prove2me | solution 1 for GlobalTheory.T.sepClosure_exists_pow_mem_range_of_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:27.835855+00:00
-- url     : https://prove2.me/submissions/76e865a3-bfb4-47c6-8441-54d589f93da5

import Mathlib
import Definitions.hex_25.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepClosureFiniteExtPowMemRange
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_39.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepClosureFiniteExtPowMemRangeStatement
import Theorems.hex_d7.hex_c4.Thm_GlobalTheory_Published_AbVarRed_sepClosure_finiteExt_pow_mem_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L Ω Ω' : Type) [Field K] [Field L] [Field Ω] [Field Ω'] [Algebra K L] [FiniteDimensional K L] [Algebra K Ω] [IsSepClosure K Ω] [Algebra L Ω'] [IsSepClosure L Ω'] [Algebra K Ω'] [IsScalarTower K L Ω'] (j : Ω →ₐ[K] Ω') (y : Ω'), ∃ (m : ℕ) (x : Ω), 0 < m ∧ y ^ m = j x ∧ ∀ a b : Ω', (a - b) ^ m = a ^ m - b ^ m := by
  first | exact @GlobalTheory.Published.AbVarRed.sepClosure_finiteExt_pow_mem_range | exact GlobalTheory.Published.AbVarRed.sepClosure_finiteExt_pow_mem_range | (intros; apply GlobalTheory.Published.AbVarRed.sepClosure_finiteExt_pow_mem_range <;> assumption)
end _root_.GlobalTheory.T
