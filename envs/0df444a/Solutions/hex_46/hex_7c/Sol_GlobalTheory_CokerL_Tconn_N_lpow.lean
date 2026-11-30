-- Prove2me | solution 1 for GlobalTheory.CokerL.Tconn.N_lpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:34:44.689075+00:00
-- url     : https://prove2.me/submissions/95b05735-6885-41fa-9690-efddcda899e6

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerDerivationPreservesBreuilKisinSumSubmodule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CokerL GlobalTheory.CokerL.Tconn
namespace GlobalTheory.CokerL.Tconn
theorem _root_.solution {K : Type} [NormedField K] (l b : ℕ) : N K ((l : K⟦X⟧) ^ b) = 0 := by
  rw [← Nat.cast_pow]; exact Derivation.map_natCast _ _
end GlobalTheory.CokerL.Tconn
