-- Prove2me | solution 3 for Scott1982.InfoSys.expFunctor_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:05.585473+00:00
-- url     : https://prove2.me/submissions/2ce4c910-cd6c-4c93-969c-1d0e6ce5c7d9

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_81.hex_d3.Def_Scott1982_Factoid65
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Definitions.hex_c7.hex_f3.Def_Scott1982_Factoid77
set_option autoImplicit true
universe u
open Scott1982
open Scott1982.Constructive
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Scott1982.InfoSys
attribute [instance] InfoSysObj.decEq
open ApproximableMap
theorem solution (A Z : InfoSysObj.{u}) :
    (expFunctor A).obj Z = InfoSysObj.exp A Z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
