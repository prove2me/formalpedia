-- Prove2me | solution 1 for GlobalTheory.T.archimedean_eigenvector_idele_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:08:47.545359+00:00
-- url     : https://prove2.me/submissions/8b6d7eb5-725b-4df2-a332-0b9dbdfe4214

import Mathlib
import Definitions.hex_fc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanEigenvectorIdeleMem
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_91.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanEigenvectorIdeleMemStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e1.hex_4e.Thm_GlobalTheory_ThK_LemF_IwasawaScal_idele_mem_idelesAt_inf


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ : ℕ),
    H.IsAdapted σ B X X₁ i₀ i₁ → ∀ p ∈ UAt σ X (evI F), ∀ t : (AE F E)ˣ,
    mat p *ᵥ incV F H.x = t.1 • incV F H.x → t ∈ idelesAt E (evI F) := by
  first | exact @GlobalTheory.ThK.LemF.IwasawaScal.idele_mem_idelesAt_inf | exact GlobalTheory.ThK.LemF.IwasawaScal.idele_mem_idelesAt_inf | (intros; apply GlobalTheory.ThK.LemF.IwasawaScal.idele_mem_idelesAt_inf <;> assumption)
end _root_.GlobalTheory.T
