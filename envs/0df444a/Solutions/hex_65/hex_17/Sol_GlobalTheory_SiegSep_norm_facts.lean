-- Prove2me | solution 1 for GlobalTheory.SiegSep.norm_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:09:56.692134+00:00
-- url     : https://prove2.me/submissions/25d1b1df-bd5b-4fad-a3b0-c93f1c91cca0

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2Action
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.SiegSep
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ
namespace GlobalTheory.SiegSep
theorem _root_.solution {M : ℕ} (hM : 0 < M) {a b : ℤ} (hab : ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b)) :
    (((a % M).toNat : ℕ) : ℤ) = a % M ∧ (((b % M).toNat : ℕ) : ℤ) = b % M ∧ (a % M).toNat < M ∧
    ¬ ((M : ℤ) ∣ (((a % M).toNat : ℕ) : ℤ) ∧ (M : ℤ) ∣ (((b % M).toNat : ℕ) : ℤ)) := by
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMpos : (0 : ℤ) < M := by exact_mod_cast hM
  have ta : (((a % M).toNat : ℕ) : ℤ) = a % M := Int.toNat_of_nonneg (Int.emod_nonneg a hM0)
  have tb : (((b % M).toNat : ℕ) : ℤ) = b % M := Int.toNat_of_nonneg (Int.emod_nonneg b hM0)
  refine ⟨ta, tb, ?_, ?_⟩
  · have := Int.emod_lt_of_pos a hMpos
    omega
  · rw [ta, tb]
    rintro ⟨h1, h2⟩
    apply hab
    constructor
    · rw [← Int.emod_add_mul_ediv a M]; exact dvd_add h1 (dvd_mul_right _ _)
    · rw [← Int.emod_add_mul_ediv b M]; exact dvd_add h2 (dvd_mul_right _ _)
end GlobalTheory.SiegSep
