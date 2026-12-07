-- Prove2me | solution 1 for GlobalTheory.T.exists_multilinear_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:57:09.083518+00:00
-- url     : https://prove2.me/submissions/3b0afe06-add7-4449-abe9-b12d20c646d3

import Mathlib
import Definitions.hex_0d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFactorization
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_39.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFactorizationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_af.hex_97.Thm_GlobalTheory_PureML_pure_multilinear
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : open Classical in ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n d : ℕ) (Y : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n) (W : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E d) (M : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Model σ Y W) (ψ : AddChar (AF F) ℂ), M.IsGood ψ → ∀ T : Finset (Pl F), ∃ Ψ : SInf F (Fin n × Fin d) →ₗ[ℂ] MultilinearMap ℂ (fun v : T => (Fin n × Fin d → Fv F v) → ℂ) ((Fin n × Fin d → AF F) → ℂ), ∀ f φ, Ψ f φ = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f (fun v => if h : v ∈ T then φ ⟨v, h⟩ else M.vac v) := by
  first | exact @GlobalTheory.PureML.pure_multilinear | exact GlobalTheory.PureML.pure_multilinear | (intros; apply GlobalTheory.PureML.pure_multilinear <;> assumption)
end _root_.GlobalTheory.T
