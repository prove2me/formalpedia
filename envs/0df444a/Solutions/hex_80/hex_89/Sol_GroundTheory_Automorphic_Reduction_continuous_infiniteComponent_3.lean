-- Prove2me | solution 3 for GroundTheory.Automorphic.Reduction.continuous_infiniteComponent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:35:17.167551+00:00
-- url     : https://prove2.me/submissions/26a23674-8793-40a0-91d7-253b8e0ef3af

import Mathlib
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_2b.hex_ad.Def_GroundTheory_AutomorphicForms_ReductionDirichlet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K]
theorem solution (w : InfinitePlace K) :
    Continuous fun s : IdeleGroup K => (s : 𝔸[K]).1 w := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
