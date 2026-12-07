-- Prove2me | solution 2 for CrystallineSemistableComparison.CH.H_eq_blk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:17:23.179982+00:00
-- url     : https://prove2.me/submissions/1ad8759b-60e1-424e-a9f3-c50dc603ae28

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory
open GlobalTheory.CatH (face toLast)
universe w w' w'' v u v' u' v'' u''
open CrystallineSemistableComparison
attribute [instance] Cx.instAddCommGroup Cx.instModule
universe w₁ w₂ w₃
open CrystallineSemistableComparison.CH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
variable {F} {R' : Type} [CommRing R'] {C' : Type u'} [Category.{v'} C'] {F' : C' ⥤ ModuleCat.{w'} R'} {σ : R →+* R'}
theorem solution (F : C ⥤ ModuleCat.{0} R) (n : ℕ) : H F n = GlobalTheory.CatH.H F n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
