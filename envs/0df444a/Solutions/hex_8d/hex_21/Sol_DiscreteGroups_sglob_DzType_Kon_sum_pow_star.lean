-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.sum_pow_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:24:38.181983+00:00
-- url     : https://prove2.me/submissions/4a88b0cf-3e93-476b-9c19-1f4a1d414853

import Mathlib
import Definitions.hex_42.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsUnitIffCharpolyCoeffZeroNe
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_EqZeroOfNotPrimaryStatement
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvertibleEndInnerProductRootPowerSumMobiusStatement
import Definitions.hex_b1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobiStatement
import Definitions.hex_c0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyLinearEquiStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePowStatement
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
import Theorems.hex_05.hex_f8.Thm_DiscreteGroups_sglob_DzType_Kon_N_pos
import Theorems.hex_ad.hex_d5.Thm_DiscreteGroups_sglob_DzType_Kon_theta_pow_N
import Theorems.hex_99.hex_62.Thm_DiscreteGroups_sglob_DzType_Kon_star_eq_inv_of_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]
open scoped Classical
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution {n : ℕ} (hn : 0 < n) (θ : AlgebraicClosure F →* ℂ)
    (hθ : ∀ x y : AlgebraicClosure F, x ≠ 0 → y ≠ 0 → θ x = θ y → x = y)
    {β β' : AlgebraicClosure F} (hβ : β ∈ tor F n) (hβ' : β' ∈ tor F n) :
    ∑ l ∈ Finset.range (Nat.card F ^ n - 1), θ β ^ l * star (θ β' ^ l) =
      if β = β' then ((Nat.card F ^ n - 1 : ℕ) : ℂ) else 0 := by
  have hN := N_pos (F := F) hn
  have e1 := theta_pow_N θ hβ
  have e2 := theta_pow_N θ hβ'
  have h0 : θ β' ≠ 0 := by
    intro h; rw [h, zero_pow hN.ne'] at e2; exact zero_ne_one e2
  have hs : star (θ β') = (θ β')⁻¹ := star_eq_inv_of_pow hN e2
  have hw : ∀ l, θ β ^ l * star (θ β' ^ l) = (θ β * (θ β')⁻¹) ^ l := by
    intro l; rw [star_pow, hs, mul_pow, inv_pow]
  simp_rw [hw]
  have hwN : (θ β * (θ β')⁻¹) ^ (Nat.card F ^ n - 1) = 1 := by
    rw [mul_pow, inv_pow, e1, e2, inv_one, one_mul]
  split_ifs with hb
  · subst hb
    rw [mul_inv_cancel₀ h0]; simp
  · have hne : θ β * (θ β')⁻¹ ≠ 1 := by
      intro h
      have h' : θ β = θ β' := by
        rw [mul_inv_eq_one₀ h0] at h; exact h
      have n0 : ∀ {x : AlgebraicClosure F}, x ∈ tor F n → x ≠ 0 := by
        intro x hx h; rw [h] at hx
        have : (0 : AlgebraicClosure F) ^ (Nat.card F ^ n - 1) = 1 := hx
        rw [zero_pow hN.ne'] at this; exact zero_ne_one this
      exact hb (hθ _ _ (n0 hβ) (n0 hβ') h')
    rw [geom_sum_eq hne, hwN, sub_self, zero_div]
end DiscreteGroups.sglob.DzType.Kon
