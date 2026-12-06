-- Prove2me | solution 2 for GlobalTheory.T.isBlockUnitaryFiniteSubspace_map_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:54:54.934335+00:00
-- url     : https://prove2.me/submissions/0f929bdb-2b25-4aa5-bfff-9b42a7cbb6a2

import Mathlib
import Definitions.hex_62.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceMapIntertwiner
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceMapIntertwinerStatement
import Theorems.hex_26.hex_35.Thm_GlobalTheory_HoweR_unitOn_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι M : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] (s : ι → Bool) (F : ι → ι → Module.End ℂ M), ∀ (M' : Type) [AddCommGroup M'] [Module ℂ M'] (F' : ι → ι → Module.End ℂ M') (f : M →ₗ[ℂ] M') (U : Submodule ℂ M), (∀ a b, s a = s b → ∀ x ∈ U, f (F a b x) = F' a b (f x)) → UnitOn s F U → UnitOn s F' (U.map f) := by
  first | exact @GlobalTheory.HoweR.unitOn_map | exact GlobalTheory.HoweR.unitOn_map | (intros; apply GlobalTheory.HoweR.unitOn_map <;> assumption)
end _root_.GlobalTheory.T
