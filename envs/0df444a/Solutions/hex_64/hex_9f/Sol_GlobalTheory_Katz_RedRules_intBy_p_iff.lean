-- Prove2me | solution 1 for GlobalTheory.Katz.RedRules.intBy_p_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:07:21.041977+00:00
-- url     : https://prove2.me/submissions/912cad35-c250-4af2-bfb8-338f462829b2

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_2f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesReductionModPrimeRules
import Theorems.hex_72.hex_11.Thm_GlobalTheory_Katz_RedRules_constantCoeff_p_mul
import Theorems.hex_6e.hex_d4.Thm_GlobalTheory_Katz_RedRules_exists_p_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.RedRules
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (σ : Type)
namespace GlobalTheory.Katz.RedRules
theorem _root_.solution [PerfectRing k p] (f : MvPowerSeries σ (Fr p k)) :
    f ∈ intBy p k σ p ↔ Red p f 0 := by
  constructor
  · intro hf α
    obtain ⟨v, hv⟩ := hf α
    exact ⟨_, hv, by rw [constantCoeff_p_mul, map_zero]⟩
  · intro hf α
    obtain ⟨w, hw, h0⟩ := hf α
    rw [map_zero] at h0
    obtain ⟨v, rfl⟩ := exists_p_mul p k w h0
    exact ⟨v, hw⟩
end GlobalTheory.Katz.RedRules
