-- Prove2me | solution 1 for GlobalTheory.TensorDecomp.prodAt_erase_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:17:42.323339+00:00
-- url     : https://prove2.me/submissions/4fec88ef-1ff5-4572-b6b4-cbc30cfb7a5c

import Mathlib
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamilies
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace GlobalTheory.TensorDecomp
theorem _root_.solution [DecidableEq ι] (x : ∀ i, cyc a i w₀) (i : ι) {α : Module.End ℂ W}
    (hα : α ∈ alg a i) : Commute α (prodAt hc s x (Finset.univ.erase i)) := by
  unfold prodAt
  apply Finset.noncommProd_commute
  intro j hj
  exact commute_alg hc (Finset.ne_of_mem_erase hj).symm hα (s j (x j)).2
end GlobalTheory.TensorDecomp
