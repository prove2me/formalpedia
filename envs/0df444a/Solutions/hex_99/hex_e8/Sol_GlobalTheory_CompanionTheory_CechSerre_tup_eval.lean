-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.tup_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:40:00.781343+00:00
-- url     : https://prove2.me/submissions/680377f1-f22d-4f17-83ce-69387e8325de

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Theorems.hex_3a.hex_0a.Thm_GlobalTheory_CompanionTheory_CechSerre_tupI_val
import Theorems.hex_99.hex_73.Thm_CrystallineSemistableComparison_ExtensionDiagram_mk_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {ι : Type}
  (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) (F : C ⥤ ModuleCat.{w} R) {p q : ℕ}
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution (f : CH.Cn (CH.elF (CH.cech (idxπ U hU) p) F) q)
    (s : ComposableArrows (CH.cech (idxπ U hU) p).Elements q) :
    @Eq (F.obj (s.obj (Fin.last q)).1) (f (tupL U hU s ⋙ tupF U hU (tupI U hU s))) (f s) :=
  ExtensionDiagram.mk_congr F f (s ⋙ CategoryOfElements.π _)
    (y := fun k => ((tupL U hU s ⋙ tupF U hU (tupI U hU s)).obj k).2) (y' := fun k => (s.obj k).2)
    (fun φ => ((tupL U hU s ⋙ tupF U hU (tupI U hU s)).map φ).2) (fun φ => (s.map φ).2)
    (funext fun k => Subtype.ext (funext fun a => Subtype.ext (tupI_val U hU s k a)))
end GlobalTheory.CompanionTheory.CechSerre
