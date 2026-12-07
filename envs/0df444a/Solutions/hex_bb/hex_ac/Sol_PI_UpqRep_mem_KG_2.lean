-- Prove2me | solution 2 for PI.UpqRep.mem_KG
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:59.067209+00:00
-- url     : https://prove2.me/submissions/5c8a3fab-0901-458d-ba6f-c29afe1aaf85

import Mathlib
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Topology
open scoped InnerProductSpace ContDiff
noncomputable section
open PI PI.UpqRep
theorem solution {n : ℕ} (ε : Fin n → Bool) (g : UJ ε) : g ∈ KG ε ↔ toM g ∈ Kset ε := by 
  exact Iff.rfl
