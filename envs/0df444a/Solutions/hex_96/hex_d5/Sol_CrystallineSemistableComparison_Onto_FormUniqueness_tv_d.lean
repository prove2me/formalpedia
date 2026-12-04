-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormUniqueness.tv_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:43.357266+00:00
-- url     : https://prove2.me/submissions/01293fdb-8b5b-49f7-ae00-6c560cdc0370

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormUniqueness
open CrystallineSemistableComparison.Onto Pb HT CH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable (A : C ⥤ CommAlgCat.{0} R)
namespace CrystallineSemistableComparison.Onto.FormUniqueness
theorem _root_.solution {p m : ℕ} (s : ComposableArrows C m) (f : Cn (modF A) p) (g : Fin (p + 2) → Fin (m + 1)) (hg : Monotone g) :
    tv A s (d (modF A) p f) g hg = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      tv A s f (g ∘ i.succAbove) (hg.comp (Fin.strictMono_succAbove i).monotone) :=
  CrystallineSemistableComparison.Auxff.term_d (modF A) s f g hg
end CrystallineSemistableComparison.Onto.FormUniqueness
