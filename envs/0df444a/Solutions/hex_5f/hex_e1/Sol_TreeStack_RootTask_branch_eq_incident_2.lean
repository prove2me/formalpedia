-- Prove2me | solution 2 for TreeStack.RootTask.branch_eq_incident
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:57:34.354097+00:00
-- url     : https://prove2.me/submissions/406c55e6-fafa-4fdb-abad-f0e9e338ce99

import Mathlib
import Definitions.hex_08.hex_57.Def_TreeStack_Boundary
import Definitions.hex_4e.hex_a5.Def_TreeStack_RootScore
set_option autoImplicit false
open TreeStack
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] {T : FiniteTree V}
theorem solution
    {T : FiniteTree V} {C : Configuration V} {r : V}
    (t : RootTask T C r) (h : T.graph.Adj t.1 r) :
    t.branch = incidentBranch T r t.1 h := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
