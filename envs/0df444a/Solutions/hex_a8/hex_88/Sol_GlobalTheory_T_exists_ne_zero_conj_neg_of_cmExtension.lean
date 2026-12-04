-- Prove2me | solution 1 for GlobalTheory.T.exists_ne_zero_conj_neg_of_cmExtension
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:10:42.922349+00:00
-- url     : https://prove2.me/submissions/bc32c0d1-f976-467b-8f00-4293b633e2f9

import Mathlib
import Definitions.hex_48.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroConjNegOfCmExtension
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_89.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroConjNegOfCmExtensionStatement
import Theorems.hex_34.hex_56.Thm_GlobalTheory_CMTraceZero_exists_ne_zero_conj_neg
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
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∃ ξ₀ : E, ξ₀ ≠ 0 ∧ σ ξ₀ = -ξ₀ := by
  first | exact @GlobalTheory.CMTraceZero.exists_ne_zero_conj_neg | (intros; apply GlobalTheory.CMTraceZero.exists_ne_zero_conj_neg <;> all_goals assumption)
