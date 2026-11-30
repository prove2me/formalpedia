-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CyclicCocycle.infinite_of_localField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:17:26.717844+00:00
-- url     : https://prove2.me/submissions/7a9a3969-0a17-4f5a-b715-fca9b8da2eff

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle
namespace GlobalTheory.CompanionTheory.CyclicCocycle
theorem _root_.solution (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Infinite K := by
  obtain ⟨r, hr0, hr1⟩ := Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation K)
  by_contra h
  rw [not_infinite_iff_finite] at h
  have hr : r ≠ 0 := fun h0 => hr0 (by simp [h0])
  obtain ⟨m, hm, hmm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (Units.mk0 r hr))
  have h1 : r ^ m = 1 := by simpa using congrArg Units.val hmm
  have h2 : (ValuativeRel.valuation K r) ^ m = 1 := by rw [← map_pow, h1, map_one]
  exact absurd h2 (pow_lt_one₀ zero_le' hr1 hm.ne').ne
end GlobalTheory.CompanionTheory.CyclicCocycle
