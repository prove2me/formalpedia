-- Prove2me | solution 2 for P2M_GlobalTheory_ThK_PlaneCo_Rat_incM_mul__8f1f665112ad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:49:28.424777+00:00
-- url     : https://prove2.me/submissions/8e7bd1b8-1825-4709-8d50-ed7d3c35d440

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_45.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRationalPoints
import Theorems.hex_db.hex_dd.Thm_PositivityTheory_Mix_Adapt_incM_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.Rat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {l m k : Type} [Fintype m] (A : Matrix l m E) (B : Matrix m k E) :
    incM F (A * B) = incM F A * incM F B := by
  first
  | exact (PositivityTheory.Mix.Adapt.incM_mul A B)
  | (intros; exact (PositivityTheory.Mix.Adapt.incM_mul A B))
  | (apply PositivityTheory.Mix.Adapt.incM_mul <;> first | assumption | infer_instance)
