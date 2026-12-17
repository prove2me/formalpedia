-- Prove2me | solution 1 for GlobalTheory.T.nonempty_siegelFamily_of_divisor_level_same_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:07:01.555352+00:00
-- url     : https://prove2.me/submissions/3b09c17a-0d71-4793-a67c-fb1a7d3f1b67

import Mathlib
import Definitions.hex_44.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySiegelFamilyOfDivisorLevelSamePrimes
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_77.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySiegelFamilyOfDivisorLevelSamePrimesStatement
import Theorems.hex_11.hex_67.Thm_GlobalTheory_SiegLev_sFam_down


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ h n N : ℕ, 3 ≤ n → Odd N → n ∣ N → (∃ a, N ∣ n ^ a) → Nonempty (SFam h N (zetaAway N)) → Nonempty (SFam h n (zetaAway n)) := by
  first | exact @GlobalTheory.SiegLev.sFam_down | exact GlobalTheory.SiegLev.sFam_down | (intros; apply GlobalTheory.SiegLev.sFam_down <;> assumption)
end _root_.GlobalTheory.T
