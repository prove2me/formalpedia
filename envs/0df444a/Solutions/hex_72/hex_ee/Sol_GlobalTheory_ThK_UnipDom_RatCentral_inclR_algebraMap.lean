-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.RatCentral.inclR_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:39:30.755566+00:00
-- url     : https://prove2.me/submissions/07f39a96-fa1e-4a42-8ca9-63fa6be7f3ad

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (q : F) :
    inclR (F := F) (AF F) (algebraMap F E q) = algebraMap (AF F) (AE F E) (algebraMap F (AF F) q) := by
  rw [← IsScalarTower.algebraMap_apply]; simp [inclR]
