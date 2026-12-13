-- Prove2me | solution 2 for GlobalTheory.cechAbCubeMap_app_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:49.110174+00:00
-- url     : https://prove2.me/submissions/5089045b-22d0-4d84-83ab-0096dc27f491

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
variable {T : Type w} [TopologicalSpace T] {ι : Type}
  (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{v}) {Q Q' : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{v}}
  (V : Opens T) (U : ι → Opens T)
variable {P}
theorem solution (φ : P ⟶ Q) (s : Finset ι) (x : P.obj (op (cechOpen V U s))) :
    ((cechAbCubeMap V U φ).app s).hom x = φ.app (op (cechOpen V U s)) x := by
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
  | (try unfold cechAbCubeMap; try unfold app; try unfold cechOpen; first | rfl | simp_all | ring | omega | grind | aesop)
