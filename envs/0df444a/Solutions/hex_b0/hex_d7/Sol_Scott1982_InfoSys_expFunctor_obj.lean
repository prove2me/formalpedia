-- Prove2me | solution 1 for Scott1982.InfoSys.expFunctor_obj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:41.137633+00:00
-- url     : https://prove2.me/submissions/03ea770b-6ce1-4388-9e7e-1193e94a492a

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
namespace Scott1982.InfoSys
theorem _root_.solution (A Z : InfoSysObj.{u}) :
    (expFunctor A).obj Z = InfoSysObj.exp A Z :=
  rfl
end Scott1982.InfoSys
