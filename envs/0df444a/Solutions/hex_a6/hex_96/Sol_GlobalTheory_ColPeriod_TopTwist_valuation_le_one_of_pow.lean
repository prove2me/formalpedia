-- Prove2me | solution 1 for GlobalTheory.ColPeriod.TopTwist.valuation_le_one_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:45:37.825922+00:00
-- url     : https://prove2.me/submissions/fa84cc27-71ff-4bef-919b-a099f88969af

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_21.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator GlobalTheory.LastSteps
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod GlobalTheory.ColPeriod.TopTwist
namespace GlobalTheory.ColPeriod.TopTwist
theorem _root_.solution {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) {x : K} {k : ℕ}
    (hk : k ≠ 0) (h : x ^ k = 1) : w.valuation K x ≤ 1 := by
  by_contra hn
  have h1 := one_lt_pow₀ (not_le.1 hn) hk
  rw [← map_pow, h, map_one] at h1
  exact lt_irrefl _ h1
end GlobalTheory.ColPeriod.TopTwist
