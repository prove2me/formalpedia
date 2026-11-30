-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.third_flow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:37.260081+00:00
-- url     : https://prove2.me/submissions/019d8428-ad00-4c43-8ad7-c7238bcdd672

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
import Theorems.hex_9a.hex_b6.Thm_GlobalTheory_MomOne_ChordLaw_der_two
import Theorems.hex_cb.hex_a7.Thm_GlobalTheory_MomOne_ChordLaw_der_three
import Theorems.hex_02.hex_1b.Thm_GlobalTheory_MomOne_ChordLaw_der_eqn
import Theorems.hex_97.hex_7e.Thm_GlobalTheory_MomOne_ChordLaw_third_eqn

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
theorem _root_.solution [IsDomain A] {D : Derivation R A A} {W : WeierstrassCurve A} (hD : Const D W)
    {u₀ u₁ u₃ l n : A}
    (h₀ : eqn W u₀ (l * u₀ + n) = 0) (h₁ : eqn W u₁ (l * u₁ + n) = 0) (hne : u₀ ≠ u₁)
    (h₃ : k3 W l * u₃ = -(k3 W l * (u₀ + u₁)) - k2 W l n) (hk : k3 W l ≠ 0)
    (j₀ : fu W u₀ (l * u₀ + n) ≠ 0) (j₁ : fu W u₁ (l * u₁ + n) ≠ 0)
    (d₀ : D u₀ = fu W u₀ (l * u₀ + n)) (d₁ : D u₁ = 0) :
    D u₃ = -fu W u₃ (l * u₃ + n) := by
  have e₀ : D (l * u₀ + n) = fw W u₀ (l * u₀ + n) := by
    apply mul_left_cancel₀ j₀
    rw [der_eqn hD h₀, d₀, mul_comm]
  have e₁ : D (l * u₁ + n) = 0 := by
    apply mul_left_cancel₀ j₁
    rw [der_eqn hD h₁, d₁, mul_zero, mul_zero]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, d₀, d₁] at e₀ e₁
  have hl : D l = k3 W l * (u₀ - u₃) := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hne)
    linear_combination e₀ - e₁ + (third_eqn h₀ h₁ hne h₃).2
  have hn : D n = -(u₁ * (k3 W l * (u₀ - u₃))) := by
    rw [← hl]; linear_combination e₁
  obtain ⟨h1, h2, h3, h4, h6⟩ := hD
  have hk3 : D (k3 W l) = (W.a₂ + 2 * W.a₄ * l + 3 * W.a₆ * l ^ 2) * D l := by
    simp only [k3, map_add, Derivation.leibniz, Derivation.leibniz_pow, h2, h4, h6,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero]
    push_cast
    ring
  have hk2 : D (k2 W l n) = (W.a₁ + 2 * W.a₃ * l + 2 * W.a₄ * n + 6 * W.a₆ * l * n) * D l +
      (W.a₂ + 2 * W.a₄ * l + 3 * W.a₆ * l ^ 2) * D n := by
    simp only [k2, map_add, Derivation.leibniz, Derivation.leibniz_pow, h1, h2, h3, h4, h6,
      smul_eq_mul, nsmul_eq_mul, der_two, der_three]
    push_cast
    ring
  have := congrArg D h₃
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, d₀, d₁, hk3, hk2, hl, hn] at this
  apply mul_left_cancel₀ hk
  generalize k3 W l = κ at *
  simp only [fu] at *
  linear_combination this
end GlobalTheory.MomOne.ChordLaw
