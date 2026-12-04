-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormUniqueness.tv_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:02:16.118825+00:00
-- url     : https://prove2.me/submissions/5bf9b11c-fb8d-425c-ad36-bedc29ed33d1

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
import Theorems.hex_8b.hex_8a.Thm_GlobalTheory_CatH_DSq_term_congr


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
theorem _root_.solution {m p : ℕ} (s : ComposableArrows C m) (f : Cn (modF A) p) {g g' : Fin (p + 1) → Fin (m + 1)}
    (hg : Monotone g) (hg' : Monotone g') (e : ∀ t, (g t : ℕ) = g' t) : tv A s f g hg = tv A s f g' hg' :=
  term_congr _ s f hg hg' (funext fun t => Fin.ext (e t))
end CrystallineSemistableComparison.Onto.FormUniqueness
