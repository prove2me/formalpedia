-- Prove2me | solution 1 for GlobalTheory.T.unipotentRadical_isotropicFlag_moves_step_into_prev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:24:44.087745+00:00
-- url     : https://prove2.me/submissions/0e4835b3-3dca-4df9-913c-46d7843e6bc4

import Mathlib
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalIsotropicFlagMovesStepIntoPrev
import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalIsotropicFlagMovesStepIntoPrevStatement
import Theorems.hex_69.hex_14.Thm_GlobalTheory_unipRadical_moves_step_into_prev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] {M : Formalism.MainNotions.S.Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : Formalism.MainNotions.S.Loc.HermSp M V} {r : ℕ} (Fr : Formalism.MainNotions.S.LocNG.FrameD H r) (n : V ≃ₗ[E] V), n ∈ Fr.N → ∀ j : ℕ, j ≤ r → ∀ v ∈ Fr.Fj j, n v - v ∈ Fr.Fj (j - 1) ∧ n.symm v - v ∈ Fr.Fj (j - 1) := by
  first | exact @GlobalTheory.unipRadical_moves_step_into_prev | exact GlobalTheory.unipRadical_moves_step_into_prev | (intros; apply GlobalTheory.unipRadical_moves_step_into_prev <;> assumption)
end _root_.GlobalTheory.T
