-- Prove2me | solution 1 for GlobalTheory.Katz.WittHaus.isUnit_natCast_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:39:59.324983+00:00
-- url     : https://prove2.me/submissions/7b92ea0b-4650-40d9-92ca-f9057974b5ee

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstOfZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.WittHaus
namespace GlobalTheory.Katz.WittHaus
theorem _root_.solution (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (u : ℕ)
    (hu : ¬ p ∣ u) : IsUnit (u : WittVector p k) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  intro h0
  have : (WittVector.constantCoeff (u : WittVector p k)) = 0 := h0
  rw [map_natCast, CharP.cast_eq_zero_iff k p] at this
  exact hu this
end GlobalTheory.Katz.WittHaus
