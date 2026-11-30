-- Prove2me | solution 1 for GlobalTheory.T.map_trace_adjoinRoot_eq_trace_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:07:43.886797+00:00
-- url     : https://prove2.me/submissions/5015976d-9329-4c42-b213-d021a25858f2

import Mathlib
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAdjoinRootMap
import Mathlib
import Definitions.hex_2c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAdjoinRootMapStatement
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_trace_adjoinRoot_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S : Type) [CommRing R] [CommRing S] (g : R →+* S) (h : R[X]), h.Monic → ∀ x : AdjoinRoot h, g (Algebra.trace R (AdjoinRoot h) x) = Algebra.trace S (AdjoinRoot (h.map g)) (AdjoinRoot.map g h (h.map g) dvd_rfl x) := by
  first | exact @GlobalTheory.trace_adjoinRoot_map | exact GlobalTheory.trace_adjoinRoot_map | (intros; apply GlobalTheory.trace_adjoinRoot_map <;> assumption)
end _root_.GlobalTheory.T
