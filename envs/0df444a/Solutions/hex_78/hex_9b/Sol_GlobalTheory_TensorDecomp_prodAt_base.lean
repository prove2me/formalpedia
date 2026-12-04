-- Prove2me | solution 1 for GlobalTheory.TensorDecomp.prodAt_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:40:14.654028+00:00
-- url     : https://prove2.me/submissions/f9dfb28d-0954-4d9a-bb49-9b2cc9888b78

import Mathlib
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamilies
import Theorems.hex_0c.hex_1e.Thm_GlobalTheory_TensorDecomp_prodAt_empty
import Theorems.hex_ae.hex_80.Thm_GlobalTheory_TensorDecomp_prodAt_insert
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorDecomp
open GlobalTheory.Chain.IoLift Module
variable {ι : Type} [Fintype ι] {W : Type} [AddCommGroup W] [Module ℂ W] {G : ι → Type}
  {a : ∀ i, G i → Module.End ℂ W} (hc : ∀ i j, i ≠ j → ∀ g h, a i g * a j h = a j h * a i g)
  {w₀ : W} (s : ∀ i, cyc a i w₀ →ₗ[ℂ] alg a i)
variable (hs : ∀ i y, (s i y : Module.End ℂ W) w₀ = y)
include hs
namespace GlobalTheory.TensorDecomp
theorem _root_.solution (S : Finset ι) :
    prodAt hc s (fun i => ⟨w₀, self_mem_cyc i w₀⟩) S w₀ = w₀ := by
  classical
  refine Finset.induction_on S ?_ ?_
  · rw [prodAt_empty hc s, Module.End.one_apply]
  · intro j S hj ih
    rw [prodAt_insert hc s _ hj, Module.End.mul_apply, ih, hs]
end GlobalTheory.TensorDecomp
