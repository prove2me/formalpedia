-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:10:21.795695+00:00
-- url     : https://prove2.me/submissions/7d0366aa-af58-45c0-90d1-c0af7ad7e728

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Theorems.hex_e0.hex_6e.Thm_GlobalTheory_MomOne_OKArith_not_dvd
import Theorems.hex_81.hex_97.Thm_GlobalTheory_MomOne_OKArith_exists_root_mod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OKArith
variable {q : ℕ} [hq : Fact q.Prime]
namespace GlobalTheory.MomOne.OKArith
theorem _root_.solution {d k : ℕ} (hk : 4 * k = d + 1) (hs : Split d q) :
    ∃ z : ℤ_[q], z ^ 2 - z + k = 0 := by
  obtain ⟨a, ha⟩ := exists_root_mod hk hs
  have hnd := not_dvd hs
  have h1 : ‖((a ^ 2 - a + k : ℤ) : ℤ_[q])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).2 ha
  have h2 : ¬ ‖((2 * a - 1 : ℤ) : ℤ_[q])‖ < 1 := by
    rw [PadicInt.norm_int_lt_one_iff_dvd]
    intro h
    apply hnd
    have hk' : (4 : ℤ) * k = d + 1 := by exact_mod_cast hk
    have : (d : ℤ) = 4 * (a ^ 2 - a + k) - (2 * a - 1) * (2 * a - 1) := by linear_combination -hk'
    have h3 : (q : ℤ) ∣ d := by
      rw [this]; exact dvd_sub (Dvd.dvd.mul_left ha _) (Dvd.dvd.mul_left h _)
    exact_mod_cast h3
  have h3 : ‖((2 * a - 1 : ℤ) : ℤ_[q])‖ = 1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.1 h2)
  let F : Polynomial ℤ_[q] := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (k : ℤ_[q])
  have hF : ‖F.aeval (a : ℤ_[q])‖ < ‖F.derivative.aeval (a : ℤ_[q])‖ ^ 2 := by
    have e1 : F.aeval (a : ℤ_[q]) = ((a ^ 2 - a + k : ℤ) : ℤ_[q]) := by simp [F]
    have e2 : F.derivative.aeval (a : ℤ_[q]) = ((2 * a - 1 : ℤ) : ℤ_[q]) := by
      simp [F]; left; norm_num
    rw [e1, e2, h3]; simpa using h1
  obtain ⟨z, hz, -⟩ := hensels_lemma hF
  exact ⟨z, by simpa [F] using hz⟩
end GlobalTheory.MomOne.OKArith
