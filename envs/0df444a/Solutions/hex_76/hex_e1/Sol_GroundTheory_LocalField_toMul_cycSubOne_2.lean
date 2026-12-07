-- Prove2me | solution 2 for GroundTheory.LocalField.toMul_cycSubOne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:50:30.108483+00:00
-- url     : https://prove2.me/submissions/08d3f889-98c6-42d2-a535-64c31f30aad3

import Mathlib
import Definitions.hex_8d.hex_5b.Def_GroundTheory_TateCohomology_HerbrandAbstract
import Definitions.hex_63.hex_35.Def_GroundTheory_GlobalFields_HerbrandQuotients_CycTate
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
import Definitions.hex_eb.hex_6e.Def_GroundTheory_LocalFields_HerbrandCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open GroundTheory.GroupCoh GroundTheory.Global
variable {G M : Type*} [Group G] [Fintype G] [CommGroup M] [MulDistribMulAction G M]
omit [Fintype G]
theorem solution (σ : G) (x : Additive M) :
    (cycSubOne (Representation.ofMulDistribMulAction G M) σ x).toMul = σ • x.toMul / x.toMul := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
