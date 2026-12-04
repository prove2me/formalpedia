-- Prove2me | solution 1 for GlobalTheory.HomogCob.hom_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:04:07.020478+00:00
-- url     : https://prove2.me/submissions/53e21338-f15a-4567-874f-da3047767078

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous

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
open GlobalTheory GlobalTheory.HomogCob
variable {R : Type} [CommRing R]
namespace GlobalTheory.HomogCob
theorem _root_.solution {σ : Type} {n : ℕ} {g h : MvPowerSeries σ R}
    (hg : ∀ e : σ →₀ ℕ, e.degree ≠ n → coeff e g = 0)
    (hh : ∀ e : σ →₀ ℕ, e.degree ≠ n → coeff e h = 0) :
    ∀ e : σ →₀ ℕ, e.degree ≠ n → coeff e (g + h) = 0 := by
  intro e he; rw [map_add, hg e he, hh e he, add_zero]
end GlobalTheory.HomogCob
