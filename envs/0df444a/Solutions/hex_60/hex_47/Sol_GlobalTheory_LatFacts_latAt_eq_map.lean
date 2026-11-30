-- Prove2me | solution 1 for GlobalTheory.LatFacts.latAt_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:12:15.94741+00:00
-- url     : https://prove2.me/submissions/a68226e2-3f0c-44ed-8dd0-ac97f331716f

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase Module
noncomputable section
open GlobalTheory GlobalTheory.LatFacts
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.LatFacts
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin j → E)) (g : MatInf E j) :
    latAt E j Λ g = Submodule.span ℤ
      (act E j (fun w => (Matrix.of (g w))⁻¹) '' (Submodule.span ℤ (emb E j '' (Λ : Set (Fin j → E))))) := by
  have := Submodule.map_span ((act E j fun w => (Matrix.of (g w))⁻¹).restrictScalars ℤ)
    (emb E j '' (Λ : Set (Fin j → E)))
  have h2 := Submodule.span_eq ((Submodule.span ℤ (emb E j '' (Λ : Set (Fin j → E)))).map
    ((act E j fun w => (Matrix.of (g w))⁻¹).restrictScalars ℤ))
  refine Eq.trans ?_ h2.symm
  rw [this, Set.image_image]
  rfl
end GlobalTheory.LatFacts
