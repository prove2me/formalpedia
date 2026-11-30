-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR.cast_toNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:22:33.332126+00:00
-- url     : https://prove2.me/submissions/54e8bef3-1a27-43d7-8e91-91c7df2f9eb5

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_df.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralClosureCriterionSecond
import Definitions.hex_3e.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfArith

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR
open Formalism.MainNotions.TaylorLogMetric
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR
theorem _root_.solution (n : ℤ) (h : 0 ≤ n) : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR
