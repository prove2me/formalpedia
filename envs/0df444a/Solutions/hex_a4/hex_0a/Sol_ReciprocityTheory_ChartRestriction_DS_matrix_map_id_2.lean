-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.matrix_map_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:16:06.211223+00:00
-- url     : https://prove2.me/submissions/0e4916d1-f97b-4bd9-a1c2-b1f983ec7c66

import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ea.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LeadingMinorConjDiagonal
import Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_EigenvectorUnitaryMulStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution (M : Matrix (Fin n) (Fin n) ℂ) : M.map (RingHom.id ℂ) = M := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
