-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.TRGap.cpFock_eq_cpV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:16:15.309135+00:00
-- url     : https://prove2.me/submissions/33e44629-5c27-40c8-93a5-258a42822d2e

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution (i a : Fin n) : cpFock i a = cpV (Pi.single (i, a) (1 : ℂ)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
