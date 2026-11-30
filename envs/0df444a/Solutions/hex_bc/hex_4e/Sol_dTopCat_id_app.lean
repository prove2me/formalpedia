-- Prove2me | solution 1 for dTopCat.id_app
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:18:49.660524+00:00
-- url     : https://prove2.me/submissions/95cd7d0f-1889-46d1-b18e-5330ed48dc27

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Elementwise
import Definitions.hex_81.hex_fb.Def_Lean4_dTop

set_option autoImplicit true
open DirectedMap
open CategoryTheory
universe u
attribute [instance] dTopCat.str
open dTopCat
namespace dTopCat
theorem _root_.solution (X : dTopCat.{u}) (x : ↑X) : (𝟙 X : X → X) x = x := rfl
end dTopCat
