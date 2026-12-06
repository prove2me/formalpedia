-- Prove2me | solution 1 for GlobalTheory.ArchSch.mixedTracePairing_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:34:12.969677+00:00
-- url     : https://prove2.me/submissions/bf967e34-fdb8-4263-84d3-f1b2b878d37b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchSch
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.ArchSch
theorem _root_.solution {κ : Type} [Fintype κ] (x y : κ → mixedEmbedding.mixedSpace F) :
    trP F κ x y = Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (∑ i, x i * y i) := rfl
end GlobalTheory.ArchSch
