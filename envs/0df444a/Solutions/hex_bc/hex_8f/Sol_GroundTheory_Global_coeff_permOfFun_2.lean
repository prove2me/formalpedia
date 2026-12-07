-- Prove2me | solution 2 for GroundTheory.Global.coeff_permOfFun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:31:11.983462+00:00
-- url     : https://prove2.me/submissions/32ceb7a2-9b45-4021-9d3f-b7232ff08d44

import Mathlib
import Definitions.hex_8d.hex_5b.Def_GroundTheory_TateCohomology_HerbrandAbstract
import Definitions.hex_43.hex_67.Def_GroundTheory_GlobalFields_HerbrandQuotients_Cyclic
import Definitions.hex_87.hex_bb.Def_GroundTheory_GlobalFields_HerbrandQuotients_Permutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.GroupCoh MulAction
variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]
theorem solution [Finite X] (F : X → ℤ) (x : X) : (permOfFun F).coeff x = F x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
