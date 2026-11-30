-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.star_eq_inv_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:00:27.474172+00:00
-- url     : https://prove2.me/submissions/7b91d798-940f-4c9e-8ce4-ae52102be77c

import Mathlib
import Definitions.hex_42.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsUnitIffCharpolyCoeffZeroNe
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_EqZeroOfNotPrimaryStatement
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvertibleEndInnerProductRootPowerSumMobiusStatement
import Definitions.hex_b1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobiStatement
import Definitions.hex_c0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyLinearEquiStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePowStatement
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour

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
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution {c : ℂ} {N : ℕ} (hN : 0 < N) (hc : c ^ N = 1) : star c = c⁻¹ := by
  have h1 : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hc hN.ne'
  have h0 : c ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at hc; exact zero_ne_one hc
  refine eq_inv_of_mul_eq_one_left ?_
  have : star c * c = ((Complex.normSq c : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [this, Complex.normSq_eq_norm_sq, h1]; simp
end DiscreteGroups.sglob.DzType.Kon
