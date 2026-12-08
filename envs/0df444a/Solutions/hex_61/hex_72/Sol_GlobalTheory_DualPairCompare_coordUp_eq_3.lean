-- Prove2me | solution 3 for GlobalTheory.DualPairCompare.coordUp_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:28:57.70422+00:00
-- url     : https://prove2.me/submissions/2e803ec5-d156-4f23-b501-50f2ffd561d8

import Mathlib
import Definitions.hex_5c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_StdCharIffInt
import Definitions.hex_4e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke
theorem solution (A B : HSp D) (x : HeisenbergWeilMatrices.WA A B) : coordUp A B x = HMul.hMul (HeisenbergWeilMatrices.gramInvA A)ᵀ x := by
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
  | (try unfold coordUp; try unfold HMul.hMul; try unfold HeisenbergWeilMatrices.gramInvA; first | rfl | ring | abel | norm_num | simp_all | grind)
