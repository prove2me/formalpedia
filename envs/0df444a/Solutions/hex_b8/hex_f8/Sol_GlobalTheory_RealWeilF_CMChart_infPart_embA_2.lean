-- Prove2me | solution 2 for GlobalTheory.RealWeilF.CMChart.infPart_embA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:16.545984+00:00
-- url     : https://prove2.me/submissions/b68272bd-2fbd-43f5-af54-14eeff9d5152

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_2a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealChartAdeleTensorAdmissibleCMBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
open GlobalTheory GlobalTheory.RealWeilF GlobalTheory.RealWeilF.CMChart
open Formalism.L2.Fam.ThC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.RealWeilF.CMChart
theorem _root_.solution (e : E) (a : Ainf F) : infPartF F E (embA e a) = a ⊗ₜ[F] e := rfl
end GlobalTheory.RealWeilF.CMChart
