-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.EquivalenceOnIso.essSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:04:17.494064+00:00
-- url     : https://prove2.me/submissions/6d0ce518-2219-4f6e-b24c-eef19e200820

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_e3.hex_dc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_Faithful
import Theorems.hex_9f.hex_4d.Thm_CrystallineSemistableComparison_Onto_EquivalenceOnIso_obj_ext
import Theorems.hex_50.hex_86.Thm_CrystallineSemistableComparison_Onto_EquivalenceOnIso_G_lift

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.EquivalenceOnIso
open Pb HT
variable {K : Type} [CommRing K] {W Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z}
namespace CrystallineSemistableComparison.Onto.EquivalenceOnIso
theorem _root_.solution [Mono i] (U : ObjectProperty (Thick (smFun Z q))) (U' : ObjectProperty (Thick (smFun W (i ≫ q))))
    (h : ∀ T, U' T → (U ⊓ On q i) ((smS i rfl).G.obj T)) (hU : ∀ T, U ((smS i rfl).G.obj T) → U' T) (a : ℕ) :
    (morV i rfl a h).G.EssSurj where
  mem_essImage Y := by
    have hY : (U ⊓ On q i) Y.obj := Y.property
    obtain ⟨w, hw⟩ := hY.2
    have hY' : U' (lift Y.obj w hw) := hU _ (by rw [G_lift]; exact hY.1)
    exact ⟨⟨lift Y.obj w hw, hY'⟩, ⟨eqToIso (obj_ext _ _ (G_lift Y.obj w hw))⟩⟩
end CrystallineSemistableComparison.Onto.EquivalenceOnIso
