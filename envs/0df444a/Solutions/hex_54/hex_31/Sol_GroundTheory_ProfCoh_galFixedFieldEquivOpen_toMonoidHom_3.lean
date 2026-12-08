-- Prove2me | solution 3 for GroundTheory.ProfCoh.galFixedFieldEquivOpen_toMonoidHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:01:17.887375+00:00
-- url     : https://prove2.me/submissions/c0bbbc69-e22d-4c34-8820-ef5838997d5c

import Mathlib
import Definitions.hex_1c.hex_52.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantRes
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsGalois K Ksep]
theorem solution (U : OpenSubgroup Gal(Ksep/K)) :
    (galFixedFieldEquivOpen U).toMonoidHom = galFixedFieldToOpen U := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold galFixedFieldEquivOpen; try unfold toMonoidHom; try unfold galFixedFieldToOpen; first | rfl | ring | abel | norm_num | simp_all | grind)
