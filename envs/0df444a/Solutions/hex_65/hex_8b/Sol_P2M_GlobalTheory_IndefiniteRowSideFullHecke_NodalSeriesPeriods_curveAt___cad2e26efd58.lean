-- Prove2me | solution 1 for P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_curveAt___cad2e26efd58
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:55.160119+00:00
-- url     : https://prove2.me/submissions/db282e24-bb55-4fb5-b5e7-824db7bb0e92

import Mathlib
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Theorems.hex_74.hex_d9.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_shortCurve___5eef69013126

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
namespace GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
theorem _root_.solution {p : ℕ} [Fact p.Prime] (Λ : AddSubgroup ℂ) (h₂ : g₂ Λ ∈ algebraicClosure ℚ ℂ)
    (h₃ : g₃ Λ ∈ algebraicClosure ℚ ℂ) (lam : Place p) (h : disc Λ = 1) :
    (curveAt Λ h₂ h₃ lam).Δ = 1 := by
  have : (⟨g₂ Λ, h₂⟩ : Qbar) ^ 3 - 27 * (⟨g₃ Λ, h₃⟩ : Qbar) ^ 2 = 1 := Subtype.ext h
  rw [curveAt, shortCurve_Δ, ← map_one lam, ← this]
  rw [map_sub, map_mul, map_pow, map_pow, map_ofNat]
end GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
