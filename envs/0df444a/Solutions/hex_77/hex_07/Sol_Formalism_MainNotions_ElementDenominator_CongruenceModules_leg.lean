-- Prove2me | solution 1 for Formalism.MainNotions.ElementDenominator.CongruenceModules.leg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:51:45.268622+00:00
-- url     : https://prove2.me/submissions/03ebe637-2e1d-4bdd-91bb-00a4adbfbf94

import Definitions.hex_ce.hex_e3.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheoremOfExplicit
import Definitions.hex_62.hex_b0.Def_Formalism_PadicSubsetSums_StableGradedCounts_LiftingTheExponent
import Definitions.hex_3a.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfGoodExtensions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator
namespace Formalism.MainNotions.ElementDenominator.CongruenceModules
theorem _root_.solution (l n : ℕ) (hp : l.Prime) (hl : l ≠ 2) :
    ((n + padicValNat l n.factorial : ℕ) : ℝ) ≤ 3 / 2 * n := by
  have : Fact l.Prime := ⟨hp⟩
  have h3 : 3 ≤ l := by have := hp.two_le; omega
  have h1 := sub_one_mul_padicValNat_factorial (p := l) n
  have h2 : 2 * padicValNat l n.factorial ≤ (l - 1) * padicValNat l n.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : 2 * padicValNat l n.factorial ≤ n := by omega
  have h5 : (2 : ℝ) * (padicValNat l n.factorial : ℝ) ≤ n := by exact_mod_cast h4
  push_cast
  linarith
end Formalism.MainNotions.ElementDenominator.CongruenceModules
