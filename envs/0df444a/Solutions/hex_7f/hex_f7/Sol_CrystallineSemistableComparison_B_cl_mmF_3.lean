-- Prove2me | solution 3 for CrystallineSemistableComparison.B.cl_mmF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:44:35.683704+00:00
-- url     : https://prove2.me/submissions/db5ac6ae-6448-4561-91a0-49cb72ee4718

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
  | (try unfold F.map; first | rfl | ring | abel | norm_num | simp_all | grind)
