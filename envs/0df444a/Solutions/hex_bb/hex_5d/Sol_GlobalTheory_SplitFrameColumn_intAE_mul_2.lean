-- Prove2me | solution 2 for GlobalTheory.SplitFrameColumn.intAE_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:36:23.261948+00:00
-- url     : https://prove2.me/submissions/04cea8cd-42ea-48dd-ae6f-ea25fb9848a1

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_53.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceColumnMemCompletedLatticeIffFrameInteg
import Theorems.hex_ce.hex_86.Thm_GlobalTheory_SplitHecke_HeckeComp_mul_mem_intAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SplitFrameColumn
theorem _root_.solution {D : D7} {x y : Af D.host.F ⊗[D.host.F] D.host.E} (hx : x ∈ intAE D) (hy : y ∈ intAE D) :
    x * y ∈ intAE D := by
  first
  | exact (GlobalTheory.SplitHecke.HeckeComp.mul_mem_intAE hx hy)
  | (intros; exact (GlobalTheory.SplitHecke.HeckeComp.mul_mem_intAE hx hy))
  | (apply GlobalTheory.SplitHecke.HeckeComp.mul_mem_intAE <;> first | assumption | infer_instance)
