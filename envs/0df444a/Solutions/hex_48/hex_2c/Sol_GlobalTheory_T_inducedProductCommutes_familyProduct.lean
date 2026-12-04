-- Prove2me | solution 1 for GlobalTheory.T.inducedProductCommutes_familyProduct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:24:54.192142+00:00
-- url     : https://prove2.me/submissions/c0f524ff-4a68-40ea-94bf-69c263735094

import Mathlib
import Definitions.hex_4a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InducedProductCommutesFamilyProduct
import Mathlib
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_17.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InducedProductCommutesFamilyProductStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_be.hex_7c.Thm_GlobalTheory_ProdReorder_commutes_multiProd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ProdReorder
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p u : ℕ) (x : Irr k p) (dτ : Fin (u + 1) → ℕ) (τ : ∀ a, Irr k (dτ a)), (∀ a, Commutes x (τ a)) → ∀ (T N : ℕ) (e : (Σ a, Fin (dτ a)) ≃ Fin T) (h₁ : p + T = N) (h₂ : T + p = N), Nonempty ((ind₂ (stdSum h₁) (extTensor x.π (multiProd e fun a => (τ a).π))).Equiv (ind₂ (stdSum h₂) (extTensor (multiProd e fun a => (τ a).π) x.π))) := by
  first | exact @GlobalTheory.ProdReorder.commutes_multiProd | exact GlobalTheory.ProdReorder.commutes_multiProd | (intros; apply GlobalTheory.ProdReorder.commutes_multiProd <;> assumption)
end _root_.GlobalTheory.T
