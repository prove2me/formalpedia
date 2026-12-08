-- Prove2me | solution 3 for PositivityTheory.ThKF.W.actLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:27:52.139574+00:00
-- url     : https://prove2.me/submissions/ddb9f7f5-38a3-4b4e-9222-7e913523e3cf

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_bb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableOfRapidDecay
import Definitions.hex_cc.hex_ec.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanUnitIdempotentSmulMixedSpaceVecPairAs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.W
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] (c : E →ₐ[R] E)
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {JA : Matrix α α E} {JB : Matrix β β E}
theorem solution (p : GlobalTheory.WeilM.UG c JA × GlobalTheory.WeilM.UG c JB) (x : Matrix α β E) :
    actLin (R := R) c p x = GlobalTheory.WeilM.actAB c p x := by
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
  | (try unfold GlobalTheory.WeilM.actAB; first | rfl | simp_all | ring | omega | grind | aesop)
