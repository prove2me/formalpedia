-- Prove2me | solution 1 for GlobalTheory.CenOrderIso.cenOrder_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:16.669227+00:00
-- url     : https://prove2.me/submissions/23f7d6b7-30b9-4cc1-b745-e1e2642600a6

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_66.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingOfIntegersTensorPadicEquivAdjoin
import Theorems.hex_e5.hex_72.Thm_GlobalTheory_CenOrderIso_toLocal_tmul
import Theorems.hex_61.hex_fa.Thm_GlobalTheory_CenOrderIso_toLocal_injective
import Theorems.hex_f5.hex_9c.Thm_GlobalTheory_CenOrderIso_toLocal_mem
import Theorems.hex_b7.hex_4d.Thm_GlobalTheory_CenOrderIso_cenOrder_le_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKInvGood
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CenOrderIso
namespace GlobalTheory.CenOrderIso
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime],
    ∃ κ : 𝓞 F ⊗[ℤ] ℤ_[ℓ] ≃+* cenOrder ℓ F,
      ∀ c : 𝓞 F, (κ (c ⊗ₜ[ℤ] 1) : ℚ_[ℓ] ⊗[ℚ] F) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (c : F) := by
  intro F _ _ ℓ _
  let g : 𝓞 F ⊗[ℤ] ℤ_[ℓ] →+* cenOrder ℓ F := (toLocal F ℓ).codRestrict (cenOrder ℓ F) (toLocal_mem F ℓ)
  have hbij : Function.Bijective g := by
    refine ⟨fun x y h => toLocal_injective F ℓ (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := cenOrder_le_range F ℓ y y.2
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨RingEquiv.ofBijective g hbij, fun c => ?_⟩
  show toLocal F ℓ (c ⊗ₜ[ℤ] 1) = _
  rw [toLocal_tmul]; simp
end GlobalTheory.CenOrderIso
