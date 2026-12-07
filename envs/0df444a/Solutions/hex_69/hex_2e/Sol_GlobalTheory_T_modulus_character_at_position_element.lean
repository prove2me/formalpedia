-- Prove2me | solution 1 for GlobalTheory.T.modulus_character_at_position_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:13:26.06327+00:00
-- url     : https://prove2.me/submissions/e8ac2def-2f7a-4f9b-b079-cc0c1ebd87ff

import Mathlib
import Definitions.hex_24.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterAtBlockElement
import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_7c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterAtSlotElementStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_db.hex_e7.Thm_GlobalTheory_LeviBlockExponent_deltaHalf_positionElt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n i : ℕ), i + 1 ≤ n → ∀ (ϖ : kˣ),
      ((deltaHalf k (fun j : Fin (i + 2) => Fin (blockSizes₂ n i j)) (blockScalar₂ k n i ϖ) : ℂˣ) : ℂ) =
        ((nabs k ϖ ^ (((n : ℝ) - 1) / 2 - (i : ℝ)) : ℝ) : ℂ) := by
  first | exact @GlobalTheory.LeviBlockExponent.deltaHalf_positionElt | exact GlobalTheory.LeviBlockExponent.deltaHalf_positionElt | (intros; apply GlobalTheory.LeviBlockExponent.deltaHalf_positionElt <;> assumption)
end _root_.GlobalTheory.T
