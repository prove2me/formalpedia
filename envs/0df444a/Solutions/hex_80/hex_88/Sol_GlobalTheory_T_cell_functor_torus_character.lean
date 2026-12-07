-- Prove2me | solution 1 for GlobalTheory.T.cell_functor_torus_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:25.497492+00:00
-- url     : https://prove2.me/submissions/dbd758f7-db74-43dd-aed0-0885e914ba9c

import Mathlib
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacterStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_0a.hex_89.Thm_GlobalTheory_IndLineGL_CellTorus_cellFunctor_torusPt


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
    (a a' m : ℕ) (α₀ β₀ : kˣ →* ℂˣ) (b : SizeMatrix (Two (Fin a) (Fin a')) fun j : Fin 3 => Fin (blk3 m j))
    (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ Two (Fin a) (Fin a') i) (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ Fin (blk3 m j))
    (t₁ t₂ : kˣ) y,
    cellFunctor f g (detPair k a a' α₀ β₀) (torusPt k m t₁ t₂) y = (cellChar k a a' α₀ β₀ b.1 t₁ t₂ : ℂ) • y := by
  first | exact @GlobalTheory.IndLineGL.CellTorus.cellFunctor_torusPt | exact GlobalTheory.IndLineGL.CellTorus.cellFunctor_torusPt | (intros; apply GlobalTheory.IndLineGL.CellTorus.cellFunctor_torusPt <;> assumption)
end _root_.GlobalTheory.T
