-- Prove2me | solution 1 for GlobalTheory.T.unramified_cm_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:27:17.39306+00:00
-- url     : https://prove2.me/submissions/750a8dfd-eaa8-4bec-b2fb-f6d7bad4944e

import Mathlib
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmData
import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_b8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmDataStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_01.hex_28.Thm_GlobalTheory_ThKUTr_cmData_starOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x), IsCMExt F E σ → Algebra.Unramified (𝓞 F) (𝓞 E) → @Formalism.BasicNotions.CMData F E _ _ _ _ (GlobalTheory.ThKUTr.starOf σ hσ) _ := by
  first | exact @GlobalTheory.ThKUTr.cmData_starOf | exact GlobalTheory.ThKUTr.cmData_starOf | (intros; apply GlobalTheory.ThKUTr.cmData_starOf <;> assumption)
end _root_.GlobalTheory.T
