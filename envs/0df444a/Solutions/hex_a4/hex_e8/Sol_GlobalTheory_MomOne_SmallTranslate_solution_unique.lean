-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallTranslate.solution_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:13:09.982859+00:00
-- url     : https://prove2.me/submissions/d9941290-bfca-4442-8c74-b9981730bb64

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint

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
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallTranslate
theorem _root_.solution {a₁ a₂ a₃ a₄ a₆ u w w' : ℂ_[q]} (h1 : ‖a₁‖ ≤ 1) (h2 : ‖a₂‖ ≤ 1)
    (h3 : ‖a₃‖ ≤ 1) (h4 : ‖a₄‖ ≤ 1) (h6 : ‖a₆‖ ≤ 1) (hu : ‖u‖ < 1) (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1)
    (e : w = u ^ 3 + a₁ * u * w + a₂ * u ^ 2 * w + a₃ * w ^ 2 + a₄ * u * w ^ 2 + a₆ * w ^ 3)
    (e' : w' = u ^ 3 + a₁ * u * w' + a₂ * u ^ 2 * w' + a₃ * w' ^ 2 + a₄ * u * w' ^ 2 + a₆ * w' ^ 3) :
    w = w' := by
  have ad : ∀ {x y : ℂ_[q]}, ‖x‖ < 1 → ‖y‖ < 1 → ‖x + y‖ < 1 := fun hx hy =>
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  have mu : ∀ {x y : ℂ_[q]}, ‖x‖ ≤ 1 → ‖y‖ < 1 → ‖x * y‖ < 1 := fun hx hy => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt hy
  have hk : ‖a₁ * u + a₂ * (u * u) + a₃ * (w + w') + a₄ * (u * (w + w')) +
      a₆ * (w * w + w * w' + w' * w')‖ < 1 :=
    ad (ad (ad (ad (mu h1 hu) (mu h2 (mu hu.le hu))) (mu h3 (ad hw hw')))
      (mu h4 (mu hu.le (ad hw hw')))) (mu h6 (ad (ad (mu hw.le hw) (mu hw.le hw')) (mu hw'.le hw')))
  have hne : 1 - (a₁ * u + a₂ * (u * u) + a₃ * (w + w') + a₄ * (u * (w + w')) +
      a₆ * (w * w + w * w' + w' * w')) ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h] at hk
    simp at hk
  apply mul_left_cancel₀ hne
  linear_combination e - e'
end GlobalTheory.MomOne.SmallTranslate
