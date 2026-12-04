-- Prove2me | solution 1 for Formalism.L2.Col.card_submodulePairs_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:38:46.382398+00:00
-- url     : https://prove2.me/submissions/ab7663d6-f8d4-47b2-8f6c-2e731417642b

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
import Theorems.hex_7d.hex_ce.Thm_Formalism_L2_Col_card_submodulePairs_symm_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] (Q : HeightOneSpectrum (𝓞 E))
namespace Formalism.L2.Col
theorem _root_.solution (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Finite X] (i j : ℕ) :
    Nat.card (submoduleChainSet Q X i j) = Nat.card (submoduleChainSet Q X j i) := by
  by_cases h1 : (submoduleChainSet Q X i j).Nonempty
  · exact card_submodulePairs_symm_of Q h1
  by_cases h2 : (submoduleChainSet Q X j i).Nonempty
  · exact (card_submodulePairs_symm_of Q h2).symm
  rw [Set.not_nonempty_iff_eq_empty] at h1 h2
  rw [h1, h2]
end Formalism.L2.Col
