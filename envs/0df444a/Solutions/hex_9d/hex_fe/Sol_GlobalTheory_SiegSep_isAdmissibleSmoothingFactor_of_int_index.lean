-- Prove2me | solution 1 for GlobalTheory.SiegSep.isAdmissibleSmoothingFactor_of_int_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:09:09.626154+00:00
-- url     : https://prove2.me/submissions/d515cf7b-7084-458e-8e62-8bbfc7409cbd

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
theorem _root_.solution {c M : ℕ} (hM : 0 < M) (hc : 1 < c) (h6 : Nat.Coprime c 6) (hcM : c ≡ 1 [MOD M]) {a b : ℤ}
    (hab : ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b)) : admitted c ![(a : ℚ) / M, (b : ℚ) / M] := by
  refine ⟨hc, h6, ?_⟩
  have hcop : Nat.Coprime M c := by
    have := Nat.ModEq.gcd_eq hcM
    rw [Nat.gcd_one_left] at this
    exact Nat.Coprime.symm this
  have hMc : IsCoprime (M : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ∀ z : ℤ, (c : ℚ) * ((z : ℚ) / M) ∈ Set.range ((↑) : ℤ → ℚ) → (M : ℤ) ∣ z := by
    rintro z ⟨k, hk⟩
    have e : (k : ℚ) * M = c * z := by rw [hk]; field_simp
    have e' : k * (M : ℤ) = c * z := by exact_mod_cast e
    exact hMc.dvd_of_dvd_mul_left ⟨k, by rw [← e']; ring⟩
  rintro ⟨h1, h2⟩
  exact hab ⟨key a (by simpa using h1), key b (by simpa using h2)⟩
end GlobalTheory.SiegSep
