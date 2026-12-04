-- Prove2me | solution 1 for GlobalTheory.SplitDetCharF.cut_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:31:28.368155+00:00
-- url     : https://prove2.me/submissions/ae1ea7d9-bf6f-4716-a48d-aa6f614a79e1

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitDetCharF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SplitDetCharF
theorem _root_.solution {R : Type} [CommRing R] {ε e f d d' : R} (e2 : f * f = f) (a1 : ε * e = 0)
    (a2 : ε * f = f) (hd : (1 - (e + f)) * (d - 1) = 0) (e3 : d * d' = 1) :
    ((1 - ε) + ε * d) * (f * d' + (1 - f)) = 1 := by
  have e4 : ε * (d - 1) = f * (d - 1) := by
    linear_combination ε * hd + (d - 1) * (a1 + a2)
  linear_combination (1 + f * (d' - 1)) * e4 + (d - 1) * (d' - 1) * e2 + f * e3
end GlobalTheory.SplitDetCharF
