-- Prove2me | solution 1 for GlobalTheory.OntoLinAlg.op_mem_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:21:23.270232+00:00
-- url     : https://prove2.me/submissions/fb6f2330-e316-4595-8924-7f43c1a8ac5e

import Mathlib
import Definitions.hex_41.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_DecompOfNormalStatement
import Definitions.hex_83.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfMemBoth
import Theorems.hex_b8.hex_d3.Thm_GlobalTheory_OntoLinAlg_op_mem_ker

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
    (hI : Intw θ op opB) (hA : AdjClosed op) (i : I) {v : A} (hv : v ∈ (LinearMap.ker θ)ᗮ) :
    op i v ∈ (LinearMap.ker θ)ᗮ := by
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  obtain ⟨i', hi'⟩ := hA i
  rw [← LinearMap.adjoint_inner_left, ← hi']
  exact hv _ (op_mem_ker hI i' hu)
end GlobalTheory.OntoLinAlg
