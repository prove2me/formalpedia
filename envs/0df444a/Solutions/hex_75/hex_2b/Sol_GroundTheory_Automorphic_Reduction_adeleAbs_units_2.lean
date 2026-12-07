-- Prove2me | solution 2 for GroundTheory.Automorphic.Reduction.adeleAbs_units
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:30:57.759155+00:00
-- url     : https://prove2.me/submissions/9d25e342-4756-4224-b51a-1c71907e6d94

import Mathlib
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_a4.Def_GroundTheory_AutomorphicForms_ReductionBlock
import Definitions.hex_2b.hex_ad.Def_GroundTheory_AutomorphicForms_ReductionDirichlet
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K]
theorem solution (u : IdeleGroup K) : adeleAbs (u : 𝔸[K]) = ideleModule K u := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
