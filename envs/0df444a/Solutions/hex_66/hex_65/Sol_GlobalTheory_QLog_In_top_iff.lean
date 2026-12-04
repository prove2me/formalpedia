-- Prove2me | solution 1 for GlobalTheory.QLog.In.top_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:02:52.307449+00:00
-- url     : https://prove2.me/submissions/6bd58058-8dc2-43a3-bb35-9b539078c5ca

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
open GlobalTheory GlobalTheory.QLog
open GlobalTheory.Katz GlobalTheory.PDivGroup GlobalTheory.Sandwich
variable (p : ℕ) {B O : Type} (Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q]
variable {Q} {σ : Type} {d : ℕ}
variable {p} {θ : B →+* O}
namespace GlobalTheory.QLog
namespace In
theorem _root_.solution {f : MvPowerSeries σ Q} :
    In (⊤ : Ideal B) f ↔ ∃ s : MvPowerSeries σ B, map (algebraMap B Q) s = f := by
  constructor
  · intro h
    choose b _ hb using h
    refine ⟨(show MvPowerSeries σ B from fun α => b α), ?_⟩
    ext α
    rw [coeff_map, hb α]
    rfl
  · rintro ⟨s, rfl⟩ α
    exact ⟨_, trivial, coeff_map ..⟩
end In
end GlobalTheory.QLog
