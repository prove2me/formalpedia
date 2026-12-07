-- Prove2me | solution 1 for P2M_GlobalTheory_T_levi_normalizes_unipotent_radical__357ed32955a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:09:07.104755+00:00
-- url     : https://prove2.me/submissions/0877cb3c-3ba2-49b0-953f-8b36e952aed2

import Mathlib
import Definitions.hex_2b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjUnipMem
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_9b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadicalAltBis
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d8.hex_e7.Thm_GlobalTheory_ThK_LevNorm_conj_unip_mem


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁),
    ∀ (t : (AE F E)ˣ) (a : UA σ X.J), IsLevi (W₁ := X₁) H t 1 a → ∀ n ∈ unip σ X H, a * n * a⁻¹ ∈ unip σ X H := by
  first | exact @GlobalTheory.ThK.LevNorm.conj_unip_mem | exact GlobalTheory.ThK.LevNorm.conj_unip_mem | (intros; apply GlobalTheory.ThK.LevNorm.conj_unip_mem <;> assumption)
end _root_.GlobalTheory.T
