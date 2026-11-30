-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypeJumps.sqrt_mem_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:51:58.033348+00:00
-- url     : https://prove2.me/submissions/7840393a-14ad-4eca-b59b-f22882f37589

import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_4e.hex_66.Def_Formalism_PadicSubsetSums_StableGradedCounts_FrobeniusDifferenceDividedPower
import Definitions.hex_82.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ImageMemOfGens
import Definitions.hex_b5.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
import Theorems.hex_93.hex_c2.Thm_Formalism_MainNotions_EmbeddingTypeJumps_sqrt_neg_mem
import Theorems.hex_bb.hex_52.Thm_Formalism_MainNotions_EmbeddingTypeJumps_exists_prim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypeJumps
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open scoped Pointwise
variable (D : D7)
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.EmbeddingTypeJumps
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) (hpl : p ≠ l) (y : Om l)
    (hy : y ^ 2 = -(p : Om l)) : y ∈ MaximalUnramifiedExtension l := by
  obtain ⟨ζ, hζ⟩ := exists_prim (l := l) p hp
  refine sqrt_neg_mem (MaximalUnramifiedExtension l) p hp hp4 ζ hζ (IntermediateField.subset_adjoin _ _ ?_) y hy
  refine ⟨p, hp.pos, ?_, hζ.pow_eq_one⟩
  intro h
  exact hpl ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hp).mp h).symm
end Formalism.MainNotions.EmbeddingTypeJumps
