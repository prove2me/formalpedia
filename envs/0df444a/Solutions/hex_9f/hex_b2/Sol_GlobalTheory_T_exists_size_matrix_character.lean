-- Prove2me | solution 1 for GlobalTheory.T.exists_size_matrix_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:09:58.563001+00:00
-- url     : https://prove2.me/submissions/397d4b34-0963-4e89-b0df-9faf3634ce4a

import Mathlib
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_be.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterSlotExistsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4c.hex_aa.Thm_GlobalTheory_LeviBlockExponentLocal_blockScalar_mem_relParab
import Theorems.hex_09.hex_26.Thm_GlobalTheory_LeviBlockExponentLocal_norm_cellScalar_positionElt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.LeviBlockExponentLocal GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (N i : ℕ) (b : Fin 2 → ℕ) (χ : Fin 2 → kˣ →* ℂˣ), (∀ j y, ‖((χ j y : ℂˣ) : ℂ)‖ = 1) → ∀ (ϖ : kˣ)
    (bm : SizeMatrix (fun j : Fin 2 => Fin (b j)) (fun j : Fin (i + 2) => Fin (blockSizes₂ N i j)))
    (f : ∀ r, (Σ j, Fin (bm.1 r j)) ≃ Fin (b r)) (g : ∀ j, (Σ r, Fin (bm.1 r j)) ≃ Fin (blockSizes₂ N i j)),
    ∃ (r : Fin 2) (l : ℕ), l ≤ i ∧
      ‖((cellScalar f g (pairChar k b χ) ⟨blockScalar₂ k N i ϖ, blockScalar_mem_relParab N i ϖ g⟩ : ℂˣ) : ℂ)‖ =
        nabs k ϖ ^ ((1 - (b r : ℝ)) / 2 + l) := by
  first | exact @GlobalTheory.LeviBlockExponentLocal.norm_cellScalar_positionElt | exact GlobalTheory.LeviBlockExponentLocal.norm_cellScalar_positionElt | (intros; apply GlobalTheory.LeviBlockExponentLocal.norm_cellScalar_positionElt <;> assumption)
end _root_.GlobalTheory.T
