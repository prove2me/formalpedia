-- Prove2me | solution 1 for GlobalTheory.T.reduction_uniformizer_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:43:11.348075+00:00
-- url     : https://prove2.me/submissions/59bd7a14-9424-4a18-93bf-2500c84ff4c9

import Mathlib
import Definitions.hex_2f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionUniformizerNilpotent
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_fd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionUniformizerNilpotentStatement
import Theorems.hex_6d.hex_45.Thm_GlobalTheory_reduction_ker_uniformiser_eq_range_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (W k Λ : Type) [CommRing W] [IsDomain W] [Field k] [CommRing Λ] (h e : ℕ) (c : W →+* k) (ρ : Λ →+* Matrix (Fin h) (Fin h) W) (π : Λ) (u : Λˣ), (p : W) ≠ 0 → Function.Surjective c → (∀ w, c w = 0 → (p : W) ∣ w) → c p = 0 → 0 < e → (p : Λ) = π ^ e * u → ((ρ π).map c) ^ e = 0 ∧ ∀ x : Fin h → k, (ρ π).map c *ᵥ x = 0 → ∃ y, x = ((ρ π).map c) ^ (e - 1) *ᵥ y := by
  first | exact @GlobalTheory.reduction_ker_uniformiser_eq_range_pow | exact GlobalTheory.reduction_ker_uniformiser_eq_range_pow | (intros; apply GlobalTheory.reduction_ker_uniformiser_eq_range_pow <;> assumption)
end _root_.GlobalTheory.T
