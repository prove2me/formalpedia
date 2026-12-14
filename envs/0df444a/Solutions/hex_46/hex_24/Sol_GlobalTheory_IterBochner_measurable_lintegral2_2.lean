-- Prove2me | solution 2 for GlobalTheory.IterBochner.measurable_lintegral2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:01:23.651629+00:00
-- url     : https://prove2.me/submissions/e7d87f74-5ddd-4d51-9250-6450c0cd1530

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IterBochner
theorem solution {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μY : Measure Y) (μZ : Measure Z) [SFinite μY] [SFinite μZ] (g : X × Y × Z → ENNReal) (hg : Measurable g) :
    Measurable fun x => ∫⁻ y, ∫⁻ z, g (x, y, z) ∂μZ ∂μY := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
