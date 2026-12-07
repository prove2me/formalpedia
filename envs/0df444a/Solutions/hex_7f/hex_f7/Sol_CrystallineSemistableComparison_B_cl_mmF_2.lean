-- Prove2me | solution 2 for CrystallineSemistableComparison.B.cl_mmF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:36:07.751484+00:00
-- url     : https://prove2.me/submissions/7b774a4e-3250-433c-8f2a-729a8d33b319

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
theorem solution {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : F.obj X) : (F.map g).hom ((F.map f).hom x) = (F.map (f ≫ g)).hom x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
