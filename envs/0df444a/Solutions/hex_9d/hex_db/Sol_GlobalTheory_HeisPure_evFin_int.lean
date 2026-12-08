-- Prove2me | solution 1 for GlobalTheory.HeisPure.evFin_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:02:35.070818+00:00
-- url     : https://prove2.me/submissions/613ec485-9b8c-4e57-af72-86e6a7b37131

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
import Definitions.hex_75.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterAlmostUnramified
import Definitions.hex_5f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionRestrictedProduct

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
open GlobalTheory GlobalTheory.HeisPure
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HeisPure
theorem _root_.solution (z : AF F) : ∀ᶠ v in cofinite, evFin F v z ∈ v.adicCompletionIntegers F := z.2.2
end GlobalTheory.HeisPure
