-- Prove2me | solution 1 for GlobalTheory.T.primitiveClassFunction_expansion_rootSums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:01:35.103691+00:00
-- url     : https://prove2.me/submissions/cdc7857f-56ef-4987-8ce9-3d4750afc2ab

import Mathlib
import Definitions.hex_ef.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_PrimitiveClassFunctionExpansionRootSums
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_2f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_PrimitiveClassFunctionExpansionRootSumsStatement
import Theorems.hex_af.hex_d1.Thm_GlobalTheory_CuspGL_expand_primitive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F] (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V] (θ : AlgebraicClosure F →* ℂ), (∀ x y : AlgebraicClosure F, x ≠ 0 → y ≠ 0 → θ x = θ y → x = y) → ∀ (φ : Module.End F V → ℂ), IsClassFn φ → IsPrimitive φ → 0 < Module.finrank F V → ∀ g : Module.End F V, IsUnit g → glCard F (Module.finrank F V) * (Module.finrank F V : ℂ) * φ g = ∑ k ∈ Finset.range (Nat.card F ^ Module.finrank F V - 1), ipGL φ (fun g : Module.End F V => rootSum θ k (LinearMap.charpoly g)) * psi (rootSum θ k) V g := by
  first | exact @GlobalTheory.CuspGL.expand_primitive | exact GlobalTheory.CuspGL.expand_primitive | (intros; apply GlobalTheory.CuspGL.expand_primitive <;> assumption)
end _root_.GlobalTheory.T
