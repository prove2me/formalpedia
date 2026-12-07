-- Prove2me | solution 2 for GlobalTheory.CokerL.Tconn.part_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:05:14.491774+00:00
-- url     : https://prove2.me/submissions/aa1b5f46-95b2-4f2f-9f27-76a753d22e6e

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
theorem solution {K O κ : Type} {a : ℕ} [NormedField K] [CommRing O] [Algebra O K]
    (V : Submodule O (Vec K a κ)) : GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds.part ⊤ V = V := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
