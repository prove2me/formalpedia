-- Prove2me | solution 1 for GlobalTheory.T.cell_character_distinct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:37.012471+00:00
-- url     : https://prove2.me/submissions/880a1ff6-a0ac-4464-847f-dcd515784165

import Mathlib
import Definitions.hex_23.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellCharacterDistinct
import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_07.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellCharacterDistinctStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ad.hex_86.Thm_GlobalTheory_IndLineGL_CellCharNe_cellChar_ne_of_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a a' m : ℕ) (α₀ β₀ : kˣ →* ℂˣ), (∀ x, ‖((α₀ x : ℂˣ) : ℂ)‖ = 1) → (∀ x, ‖((β₀ x : ℂˣ) : ℂ)‖ = 1) → a' < a →
    ∀ b b' : SizeMatrix (Two (Fin a) (Fin a')) (fun j : Fin 3 => Fin (blk3 m j)), b ≠ b' →
      ∃ t₁ t₂ : kˣ, cellChar k a a' α₀ β₀ b.1 t₁ t₂ ≠ cellChar k a a' α₀ β₀ b'.1 t₁ t₂ := by
  first | exact @GlobalTheory.IndLineGL.CellCharNe.cellChar_ne_of_ne | exact GlobalTheory.IndLineGL.CellCharNe.cellChar_ne_of_ne | (intros; apply GlobalTheory.IndLineGL.CellCharNe.cellChar_ne_of_ne <;> assumption)
end _root_.GlobalTheory.T
