-- Prove2me | solution 1 for GlobalTheory.RestAnyFactor.evalV_singleV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:18:16.557264+00:00
-- url     : https://prove2.me/submissions/6d32f2a7-d4d5-46d5-b574-9846a47dfe1c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSingleV
import Theorems.hex_67.hex_96.Thm_GlobalTheory_RestAnyFactor_singleV_self
import Theorems.hex_65.hex_09.Thm_GlobalTheory_StdDual_singleV_self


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
open scoped RestrictedProduct
noncomputable section
open GlobalTheory GlobalTheory.RestAnyFactor
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.RestAnyFactor
theorem _root_.solution (v : Pl F) (t : Fv F v) : evalV F v (singleV F v t) = t := singleV_self v t
end GlobalTheory.RestAnyFactor
