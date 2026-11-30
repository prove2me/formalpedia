-- Prove2me | solution 1 for OAI.MaximalSeshadri.Geometry.Surface.sections_finite
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nonlocally
-- created : 2026-11-05T19:01:06.712648+00:00
-- url     : https://prove2.me/submissions/4193c20f-6268-4bd1-9176-037bb74099b2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7e.hex_11.Def_MaximalSeshadriConstants
import Definitions.hex_28.hex_e5.Def_SeshadriPrelim6
import Theorems.hex_e7.hex_ff.Thm_OAI_MaximalSeshadri_Geometry_Surface_cohomology_finite

open AlgebraicGeometry CategoryTheory Abelian TopologicalSpace
open OAI.MaximalSeshadri.Geometry

noncomputable section

theorem solution (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple)
    (M : LineBundle S.scheme) :
    letI := complexSectionModule S.structureMap M.sheaf
    Module.Finite ℂ (GlobalSections S.scheme M.sheaf) := by
  let := complexSectionModule S.structureMap M.sheaf
  let := Module.compHom (cohomology M.sheaf 0) (baseScalars S.structureMap)
  let := S.cohomology_finite L hL M 0
  let e := Ext.linearEquiv₀ (R := Γ(S.scheme,⊤)) (X := structureSheaf S.scheme) (Y := M.sheaf)
  exact Module.Finite.equiv (show cohomology M.sheaf 0 ≃ₗ[ℂ] GlobalSections S.scheme M.sheaf from
    { e.toAddEquiv with map_smul' := fun r x => e.map_smul (baseScalars S.structureMap r) x })
