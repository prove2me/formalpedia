-- Prove2me | solution 1 for GlobalTheory.LKRes.ResSplit.Qr_eq_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T17:46:57.377625+00:00
-- url     : https://prove2.me/submissions/ee516737-1545-49ec-b457-eedaa7880dac

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_78.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionBasis
import Theorems.hex_f6.hex_c4.Thm_GlobalTheory_LKRes_ResSplit_pow_sub_one_ne_zero
import Theorems.hex_1b.hex_78.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_Kn_le
import Theorems.hex_1b.hex_1e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_residue_cardinality_base_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
namespace GlobalTheory.LKRes.ResSplit
theorem _root_.solution (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 0 < r) {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ r - 1)) (hζr : ζ ∈ Qr p r) :
    Qr p r = IntermediateField.adjoin ℚ_[p] {ζ} := by
  apply le_antisymm
  · apply UnramifiedExtensions.Kn_le (Q0 p) bot_le
    intro ξ hξ
    rw [residue_cardinality_base_field] at hξ
    have : NeZero (p ^ r - 1) := ⟨pow_sub_one_ne_zero p hr⟩
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ) i
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact hζr
end GlobalTheory.LKRes.ResSplit
