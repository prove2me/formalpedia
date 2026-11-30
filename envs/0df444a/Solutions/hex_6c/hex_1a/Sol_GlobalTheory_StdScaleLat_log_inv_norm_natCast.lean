-- Prove2me | solution 1 for GlobalTheory.StdScaleLat.log_inv_norm_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:04:57.611549+00:00
-- url     : https://prove2.me/submissions/886bfa06-84fd-4f0d-9b77-47ed3d6d796b

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_de.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledStandardLatticePadicSum
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_50.hex_30.Thm_GlobalTheory_IsKroneckerChar_ne_one
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdScaleLat
namespace GlobalTheory.StdScaleLat
theorem _root_.solution (p : ℕ) [Fact p.Prime] (D : ℕ) (hD : 0 < D) :
    Real.log ‖(D : ℂ_[p])‖⁻¹ = (padicValNat p D : ℝ) * Real.log p := by
  have hpp : p.Prime := Fact.out
  have e1 : ‖(D : ℂ_[p])‖ = ‖(D : ℚ_[p])‖ := by
    rw [← PadicComplex.norm_extends' p (D : ℚ_[p])]; congr 1; simp
  obtain ⟨e, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hD.ne' p hpp.ne_one
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  have hv : padicValNat p (p ^ e * n) = e := by
    rw [padicValNat.mul (pow_ne_zero _ hpp.ne_zero) hn0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hn, add_zero]
  have hnorm : ‖((p ^ e * n : ℕ) : ℚ_[p])‖ = ((p : ℝ)⁻¹) ^ e := by
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p,
      Padic.norm_natCast_eq_one_iff.2 ((hpp.coprime_iff_not_dvd).2 hn), mul_one]
  rw [e1, hnorm, hv, inv_pow, inv_inv, Real.log_pow]
end GlobalTheory.StdScaleLat
