-- Prove2me | solution 1 for GlobalTheory.RestAnyFactor.singleV_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:20:07.395905+00:00
-- url     : https://prove2.me/submissions/841f6132-a75c-4a98-9b74-62f7e3aad9f7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSingleV
import Theorems.hex_67.hex_96.Thm_GlobalTheory_RestAnyFactor_singleV_self
import Theorems.hex_73.hex_9f.Thm_GlobalTheory_RestAnyFactor_singleV_ne
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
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
theorem _root_.solution (v : Pl F) : singleV F v 0 = 0 := by
  refine RestrictedProduct.ext _ _ fun w => ?_
  show (singleV F v 0) w = 0
  by_cases h : w = v
  · subst h; rw [singleV_self]
  · rw [singleV_ne h]
end GlobalTheory.RestAnyFactor
