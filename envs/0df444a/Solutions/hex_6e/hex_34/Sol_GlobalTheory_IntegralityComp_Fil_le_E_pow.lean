-- Prove2me | solution 1 for GlobalTheory.IntegralityComp.Fil_le_E_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:59:05.903287+00:00
-- url     : https://prove2.me/submissions/a637a077-dd92-41da-ad93-5dc3fca19f62

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingEqIntegralAddEisensteinFiltrationStatement
import Definitions.hex_6c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemEisensteinFiltrationEqEisensteinPowMulDiscStatement
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinIntegralityComputation
import Theorems.hex_f1.hex_d4.Thm_GlobalTheory_T_mem_eisensteinFiltration_eq_eisenstein_pow_mul_disc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix
noncomputable section
open GlobalTheory GlobalTheory.IntegralityComp
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
namespace GlobalTheory.IntegralityComp
theorem _root_.solution (j : ℕ) {φ : S O K e} (hφ : φ ∈ Fil O K l e j) :
    ∃ q ∈ Rpi O K l e, (φ : K⟦X⟧) = E K l e ^ j * q := GlobalTheory.T.mem_eisensteinFiltration_eq_eisenstein_pow_mul_disc O K l e j φ hφ
end GlobalTheory.IntegralityComp
