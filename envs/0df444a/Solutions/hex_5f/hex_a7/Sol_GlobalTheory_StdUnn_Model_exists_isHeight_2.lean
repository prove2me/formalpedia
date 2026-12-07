-- Prove2me | solution 2 for GlobalTheory.StdUnn.Model.exists_isHeight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:19:43.977746+00:00
-- url     : https://prove2.me/submissions/2c91c4d4-786a-48d8-8e62-4e827e378590

import Mathlib
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_09.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AllHypothesesInhabited_2cb8bcb89ae81f05
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Theorems.hex_b6.hex_c5.Thm_GlobalTheory_StdUnn_exists_height
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.Model
variable {D : D7} {n : ℕ}
theorem _root_.solution : ∃ H : G D n → ℝ≥0, IsHeight H := by
  first
  | exact (GlobalTheory.StdUnn.exists_height D n)
  | (intros; exact (GlobalTheory.StdUnn.exists_height D n))
  | (apply GlobalTheory.StdUnn.exists_height <;> first | assumption | infer_instance)
