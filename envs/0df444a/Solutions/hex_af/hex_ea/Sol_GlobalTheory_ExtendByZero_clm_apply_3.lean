-- Prove2me | solution 3 for GlobalTheory.ExtendByZero.clm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:59.673759+00:00
-- url     : https://prove2.me/submissions/e4e060a1-750a-446a-a139-bf389e8b8a4f

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictionExtendByZero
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ExtendByZero
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ₁ κ : Type} [Fintype κ₁] [Fintype κ]
theorem solution {j : κ₁ → κ} (hj : Function.Injective j) (y : κ₁ → V) : clm hj y = Function.extend j y 0 := by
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
  | (try unfold clm; try unfold Function.extend; first | rfl | simp_all | ring | omega | grind | aesop)
