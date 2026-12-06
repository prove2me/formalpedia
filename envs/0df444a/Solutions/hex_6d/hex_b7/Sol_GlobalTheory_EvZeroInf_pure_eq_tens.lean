-- Prove2me | solution 1 for GlobalTheory.EvZeroInf.pure_eq_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:28:40.28746+00:00
-- url     : https://prove2.me/submissions/3ef04a67-731e-4e80-ba15-ebd9244564e5

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.EvZeroInf
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.EvZeroInf
theorem _root_.solution (f : SInf F κ) (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ) :
    pure f φ = tens (evI F) (⇑f) (finPart φ) := rfl
end GlobalTheory.EvZeroInf
