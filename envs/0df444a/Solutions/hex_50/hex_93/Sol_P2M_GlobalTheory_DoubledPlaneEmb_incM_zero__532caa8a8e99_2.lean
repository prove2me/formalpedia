-- Prove2me | solution 2 for P2M_GlobalTheory_DoubledPlaneEmb_incM_zero__532caa8a8e99
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T01:59:22.971463+00:00
-- url     : https://prove2.me/submissions/ab1f0904-7a15-48e1-949c-ea8c80c596a6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_MixedLagrX_incM_zero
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoubledPlaneEmb
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {a b : Type} : incM F (0 : Matrix a b E) = 0 := by
  first
  | exact GlobalTheory.MixedLagrX.incM_zero
  | (intros; exact GlobalTheory.MixedLagrX.incM_zero)
  | (apply GlobalTheory.MixedLagrX.incM_zero <;> first | assumption | infer_instance)
