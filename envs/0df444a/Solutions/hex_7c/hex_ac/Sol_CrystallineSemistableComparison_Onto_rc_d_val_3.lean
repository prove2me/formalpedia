-- Prove2me | solution 3 for CrystallineSemistableComparison.Onto.rc_d_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:53:26.916178+00:00
-- url     : https://prove2.me/submissions/eb3199fd-ce6f-406a-8ad9-873a0edb25d9

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Definitions.hex_ae.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_RelInjOf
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
universe u v u' v'
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
theorem solution (F : C ⥤ ModuleCat.{0} R) (U : ObjectProperty C) {Q : ObjectProperty C} (hQ : Cosieve Q) (n : ℕ)
    (y : (RC F U hQ).X n) : ((RC F U hQ).d n y).1 = CH.d (U.ι ⋙ F) n y.1 := by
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
  | (try unfold CH.d; first | rfl | simp_all | ring | omega | grind | aesop)
