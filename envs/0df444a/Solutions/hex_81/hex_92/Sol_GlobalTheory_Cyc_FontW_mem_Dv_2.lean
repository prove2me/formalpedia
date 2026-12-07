-- Prove2me | solution 2 for GlobalTheory.Cyc.FontW.mem_Dv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:40:12.95952+00:00
-- url     : https://prove2.me/submissions/f6c7243b-f8de-4e06-bd16-4c8c9f62e918

import Mathlib
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FontW
theorem solution {l r : ℕ} {M : Type*} [AddCommGroup M] {x : M} :
    x ∈ Dv l r M ↔ ∃ y, l ^ r • y = x := by 
  exact Iff.rfl
