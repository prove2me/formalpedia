-- Prove2me | solution 1 for GlobalTheory.TensorContraction.contrL_tprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:44:02.632037+00:00
-- url     : https://prove2.me/submissions/f2855a37-d0a3-48d3-8dec-5fb6c1a8543d

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_ac.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdUpdateSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Classical
open GlobalTheory.Chain.IoLift
open GlobalTheory GlobalTheory.TensorContraction
variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, AddCommGroup (K i)] [∀ i, Module ℂ (K i)]
namespace GlobalTheory.TensorContraction
theorem _root_.solution (φ : ∀ j, K j →ₗ[ℂ] ℂ) (i : ι) (v : ∀ j, K j) :
    contrL φ i (PiTensorProduct.tprod ℂ v) = (∏ k ∈ Finset.univ.erase i, φ k (v k)) • v i := by
  rw [contrL, PiTensorProduct.lift.tprod]
  rfl
end GlobalTheory.TensorContraction
