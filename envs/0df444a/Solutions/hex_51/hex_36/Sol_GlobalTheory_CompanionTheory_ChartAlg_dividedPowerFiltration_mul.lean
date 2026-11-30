-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.dividedPowerFiltration_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:24.353076+00:00
-- url     : https://prove2.me/submissions/388a24b5-6aa0-4d7e-b0d8-6c14ce75a753

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J)
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution (a b : ℕ) : pdP δ a * pdP δ b ≤ pdP δ (a + b) := by
  rw [pdP, pdP, Ideal.span_mul_span']
  refine Ideal.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, hr, rfl⟩, _, ⟨l', hl', hr', rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨l ++ l', ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.1 hq with h | h
    · exact hl q h
    · exact hl' q h
  · rw [List.map_append, List.sum_append]
    omega
  · rw [List.map_append, List.prod_append]
end GlobalTheory.CompanionTheory.ChartAlg
