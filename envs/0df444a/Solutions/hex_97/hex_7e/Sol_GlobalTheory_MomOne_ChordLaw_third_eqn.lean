-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.third_eqn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:23:40.322553+00:00
-- url     : https://prove2.me/submissions/9a2134f6-3c5e-442e-8ab5-91c163aa1ec0

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
variable {A B : Type} [CommRing A] [CommRing B]
variable {R : Type} [CommRing R] [Algebra R A]
namespace GlobalTheory.MomOne.ChordLaw
theorem _root_.solution [IsDomain A] {W : WeierstrassCurve A} {u₀ u₁ u₃ l n : A}
    (h₀ : eqn W u₀ (l * u₀ + n) = 0) (h₁ : eqn W u₁ (l * u₁ + n) = 0) (hne : u₀ ≠ u₁)
    (h₃ : k3 W l * u₃ = -(k3 W l * (u₀ + u₁)) - k2 W l n) :
    eqn W u₃ (l * u₃ + n) = 0 ∧
      fw W u₀ (l * u₀ + n) - l * fu W u₀ (l * u₀ + n) = (u₀ - u₁) * (k3 W l * (u₀ - u₃)) := by
  have hQ : k3 W l * (u₀ ^ 2 + u₀ * u₁ + u₁ ^ 2) + k2 W l n * (u₀ + u₁) +
      (W.a₁ * n + 2 * W.a₃ * l * n + W.a₄ * n ^ 2 + 3 * W.a₆ * l * n ^ 2 - l) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hne)
    simp only [eqn, k3, k2] at *
    linear_combination h₀ - h₁
  simp only [eqn, k3, k2, fu, fw] at *
  constructor
  · linear_combination h₀ + (u₃ - u₀) * hQ + (u₃ - u₀) * (u₃ - u₁) * h₃
  · linear_combination hQ + (u₀ - u₁) * h₃
end GlobalTheory.MomOne.ChordLaw
