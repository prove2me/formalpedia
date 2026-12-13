-- Prove2me | solution 2 for GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:56.863482+00:00
-- url     : https://prove2.me/submissions/c7af6e5a-281e-4b34-b98e-797c178bd587

import Mathlib
import Definitions.hex_4b.hex_d1.Def_GroundTheory_ProfiniteCohomology_GaloisModules_CoeGalRootsOfUnityHomApply
import Definitions.hex_30.hex_92.Def_GroundTheory_ProfiniteCohomology_GaloisModules_FixedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.ProfCoh
open IntermediateField InfiniteGalois
universe u
variable {K : Type*} {L : Type u} [Field K] [Field L] [Algebra K L]
variable [IsGalois K L]
theorem solution (E : FiniteGaloisIntermediateField K L) :
    ((openNormalSubgroupEquiv.symm (OrderDual.toDual E) : OpenNormalSubgroup Gal(L/K)) :
      Subgroup Gal(L/K)) = E.fixingSubgroup := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Subgroup; try unfold Gal; try unfold E.fixingSubgroup; first | rfl | simp_all | ring | omega | grind | aesop)
