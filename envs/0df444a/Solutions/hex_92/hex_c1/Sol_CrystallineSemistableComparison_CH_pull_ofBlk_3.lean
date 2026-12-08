-- Prove2me | solution 3 for CrystallineSemistableComparison.CH.pull_ofBlk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:13:42.013466+00:00
-- url     : https://prove2.me/submissions/6da8211b-d3e9-4c54-8c18-f8f5d6dc8ffd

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
theorem solution {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R'} (m : GlobalTheory.CatH.Mor F F' σ) (n : ℕ)
    (x : GlobalTheory.CatH.H F n) : (Mor.ofBlk m).pull n x = m.pull n x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Mor.ofBlk; try unfold pull; try unfold m.pull; first | rfl | omega | ring | norm_num | simp_all | grind)
