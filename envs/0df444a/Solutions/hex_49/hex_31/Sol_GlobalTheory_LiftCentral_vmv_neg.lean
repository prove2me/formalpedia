-- Prove2me | solution 1 for GlobalTheory.LiftCentral.vmv_neg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:55:37.152962+00:00
-- url     : https://prove2.me/submissions/3999fdb3-c969-4912-99cc-55e9c23d9415

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_f1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.LiftCentral
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
theorem solution (a b : n → R) : Matrix.vecMulVec a (-b) = -Matrix.vecMulVec a b := by
  ext i j; simp [Matrix.vecMulVec_apply]
