-- Prove2me | solution 1 for GlobalTheory.GLq.Label.lab_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:16:08.281985+00:00
-- url     : https://prove2.me/submissions/2bf3c26b-3c82-4722-8597-c68520261cd7

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansionStatement
import Definitions.hex_2b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLnStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvariStatement
import Definitions.hex_b8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalListHarishChandraPairingNeZeroStatement
import Definitions.hex_a1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackeyStatement
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Theorems.hex_07.hex_04.Thm_GlobalTheory_T_cuspidalCharacter_label_unique_GLn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Label
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.Label
theorem _root_.solution (L : LabelDatum g) (hg : 5 ≤ g) (c : Pc g) (P : (ZMod g)[X]) (h : IsCuspOf L P c.2) :
    lab L c = P := by
  have hex : ∃ P, IsCuspOf L P c.2 := ⟨P, h⟩
  unfold lab
  rw [dif_pos hex]
  exact ((GlobalTheory.T.cuspidalCharacter_label_unique_GLn g L hg c.1 P _ c.2 c.2 h).1 hex.choose_spec).symm
end GlobalTheory.GLq.Label
