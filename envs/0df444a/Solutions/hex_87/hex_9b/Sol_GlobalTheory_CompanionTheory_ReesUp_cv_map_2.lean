-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.ReesUp.cv_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:51.85604+00:00
-- url     : https://prove2.me/submissions/23a3258b-3284-4aa3-9e09-506ede3d3f30

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)
theorem solution {T T' : C} (φ : T ⟶ T') (x : Φ.rees.obj T) (r : ℕ) :
    (cv Φ ((Φ.rees.map φ).hom x) r).1 = (F.map φ).hom (cv Φ x r).1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
