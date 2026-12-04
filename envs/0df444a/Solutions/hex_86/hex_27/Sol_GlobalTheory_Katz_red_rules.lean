-- Prove2me | solution 1 for GlobalTheory.Katz.red_rules
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:36:00.334938+00:00
-- url     : https://prove2.me/submissions/eb730d6b-ed8a-4dc7-89d7-cd2e290b32ab

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_2f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesReductionModPrimeRules
import Theorems.hex_b1.hex_95.Thm_GlobalTheory_Katz_RedRules_intBy_one_iff
import Theorems.hex_c7.hex_ae.Thm_GlobalTheory_Katz_RedRules_red_unique
import Theorems.hex_50.hex_a4.Thm_GlobalTheory_Katz_RedRules_red_lift
import Theorems.hex_e8.hex_eb.Thm_GlobalTheory_Katz_RedRules_red_add_sub
import Theorems.hex_c3.hex_f9.Thm_GlobalTheory_Katz_RedRules_red_smul
import Theorems.hex_64.hex_9f.Thm_GlobalTheory_Katz_RedRules_intBy_p_iff
import Theorems.hex_cb.hex_99.Thm_GlobalTheory_Katz_RedRules_intBy_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory.Katz.RedRules
namespace GlobalTheory.Katz
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (σ : Type), (∀ (f : MvPowerSeries (σ) (Fr p k)), f ∈ intBy p k σ 1 ↔ ∃ g, Red p f g) ∧ (∀ (f : MvPowerSeries (σ) (Fr p k)) g g', Red p f g → Red p f g' → g = g') ∧ (∀ g : MvPowerSeries σ k, Red p (Katz.lift p g) g) ∧ (∀ (f f' : MvPowerSeries (σ) (Fr p k)) g g', Red p f g → Red p f' g' → Red p (f + f') (g + g') ∧ Red p (f - f') (g - g')) ∧ (∀ (r : WittVector p k) (f : MvPowerSeries (σ) (Fr p k)) g, Red p f g → Red p (r • f) (WittVector.constantCoeff r • g)) ∧ (∀ f : MvPowerSeries (σ) (Fr p k), f ∈ intBy p k σ p ↔ Red p f 0) ∧ (∀ (c : WittVector p k) (f : MvPowerSeries (σ) (Fr p k)), f ∈ intBy p k σ c ↔ ∃ g ∈ intBy p k σ 1, f = c • g) := by
  intro p _ k _ _ _ σ
  exact ⟨intBy_one_iff p k σ, red_unique p k σ, red_lift p k σ, red_add_sub p k σ, red_smul p k σ,
    intBy_p_iff p k σ, intBy_iff p k σ⟩
end GlobalTheory.Katz
