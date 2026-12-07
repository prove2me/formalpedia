-- Prove2me | solution 1 for GlobalTheory.LTOmega.dvd_aeval_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:14.413488+00:00
-- url     : https://prove2.me/submissions/a4a6d36d-b70b-4ffd-b1ba-2ac8eb5045a8

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_ed.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTOmega
open PowerSeries
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
namespace GlobalTheory.LTOmega
theorem _root_.solution {p r : Polynomial R} {n : ℕ} (h : (X : R⟦X⟧) ^ n ∣ (p : R⟦X⟧) - (r : R⟦X⟧)) (w : A) :
    w ^ n ∣ Polynomial.aeval w p - Polynomial.aeval w r := by
  have h1 : (Polynomial.X : Polynomial R) ^ n ∣ p - r := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have := X_pow_dvd_iff.1 h d hd
    rwa [← Polynomial.coe_sub, Polynomial.coeff_coe] at this
  have := map_dvd (Polynomial.aeval w) h1
  rwa [map_pow, Polynomial.aeval_X, map_sub] at this
end GlobalTheory.LTOmega
