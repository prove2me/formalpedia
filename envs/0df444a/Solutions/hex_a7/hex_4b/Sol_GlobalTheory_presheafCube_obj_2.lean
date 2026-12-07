-- Prove2me | solution 2 for GlobalTheory.presheafCube_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:33.3628+00:00
-- url     : https://prove2.me/submissions/d6c099ac-6f26-43aa-955e-62673c04026f

import Mathlib
import Definitions.hex_e2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_HomologyRestrictScalarsBijective
import Definitions.hex_6c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoCechComplexMapPresheafCubeRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TopologicalSpace Opposite
universe w v u
noncomputable section
open GlobalTheory
variable {T : Type w} [TopologicalSpace T] {ι κ : Type} {R : Type u} [Ring R]
variable (P : (Opens T)ᵒᵖ ⥤ ModuleCat.{v} R) {Q Q' : (Opens T)ᵒᵖ ⥤ ModuleCat.{v} R}
variable (V : Opens T) (U : ι → Opens T)
theorem solution (s : Finset ι) :
    (presheafCube P V U).obj s = P.obj (op (cechOpen V U s)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
