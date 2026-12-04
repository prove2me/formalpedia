-- Prove2me | solution 1 for GlobalTheory.TensorDecomp.prodAt_insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:17:47.898515+00:00
-- url     : https://prove2.me/submissions/3328d15c-d6fc-4e21-b919-b605b395f578

import Mathlib
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamilies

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
omit hs
namespace GlobalTheory.TensorDecomp
theorem _root_.solution [DecidableEq ι] (x : ∀ i, cyc a i w₀) {j : ι} {S : Finset ι} (hj : j ∉ S) :
    prodAt hc s x (insert j S) = (s j (x j) : Module.End ℂ W) * prodAt hc s x S := by
  unfold prodAt
  exact Finset.noncommProd_insert_of_notMem _ _ _ _ hj
end GlobalTheory.TensorDecomp
