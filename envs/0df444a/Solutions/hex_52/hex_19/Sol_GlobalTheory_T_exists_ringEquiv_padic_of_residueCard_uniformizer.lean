-- Prove2me | solution 1 for GlobalTheory.T.exists_ringEquiv_padic_of_residueCard_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:01:43.595883+00:00
-- url     : https://prove2.me/submissions/6f2c43a9-e3f7-4146-b40d-f48260447be6

import Mathlib
import Definitions.hex_70.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRingEquivPadicOfResidueCardUniformizer
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_ac.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRingEquivPadicOfResidueCardUniformizerStatement
import Theorems.hex_da.hex_59.Thm_GlobalTheory_QpChar_exists_ringEquiv_padic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [IsTopologicalRing k] [CharZero k] (T : ℕ) [Fact T.Prime], Nat.card (IsLocalRing.ResidueField 𝒪[k]) = T → Irreducible (T : 𝒪[k]) → ∃ φ : ℚ_[T] ≃+* k, Continuous φ ∧ Continuous φ.symm ∧ ∀ x : ℚ_[T], φ x ∈ 𝒪[k] ↔ ‖x‖ ≤ 1 := by
  first | exact @GlobalTheory.QpChar.exists_ringEquiv_padic | exact GlobalTheory.QpChar.exists_ringEquiv_padic | (intros; apply GlobalTheory.QpChar.exists_ringEquiv_padic <;> assumption)
end _root_.GlobalTheory.T
