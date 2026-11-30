-- Prove2me | solution 1 for GlobalTheory.OntoLinAlg.op_mem_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:52:17.863888+00:00
-- url     : https://prove2.me/submissions/28b2da18-501d-437f-b8a1-95a88811707d

import Mathlib
import Definitions.hex_41.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_DecompOfNormalStatement
import Definitions.hex_83.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfMemBoth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.OntoLinAlg
open Formalism.IndefR.U2
variable {I A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
namespace GlobalTheory.OntoLinAlg
theorem _root_.solution {θ : A →ₗ[ℂ] B} {op : I → Module.End ℂ A} {opB : I → Module.End ℂ B}
    (hI : Intw θ op opB) (i : I) {k : A} (hk : k ∈ LinearMap.ker θ) : op i k ∈ LinearMap.ker θ := by
  rw [LinearMap.mem_ker] at hk ⊢
  rw [hI, hk, map_zero]
end GlobalTheory.OntoLinAlg
