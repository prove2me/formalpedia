-- Prove2me | solution 1 for GlobalTheory.ResEtaFOfPow.isOpen_normGrp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:31.22262+00:00
-- url     : https://prove2.me/submissions/c2697115-2148-45d2-ad34-8eabd89abbd5

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_4f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticPowOfRestrictsToQuadraticSig
import Theorems.hex_aa.hex_64.Thm_GlobalTheory_ResEtaFOfPow_exists_form
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_11.hex_24.Thm_GlobalTheory_T_quadraticForm_ideleValues_mem_nhds_one
import Theorems.hex_cc.hex_5a.Thm_GlobalTheory_VolHeckeCompare_exists_form
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
noncomputable section
open GlobalTheory GlobalTheory.ResEtaFOfPow
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ResEtaFOfPow
theorem _root_.solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) : IsOpen (normGrp F E : Set (AF F)ˣ) := by
  obtain ⟨δ, hδ, hf⟩ := exists_form h
  have h0 : δ ≠ 0 := fun e => hδ (e ▸ IsSquare.zero)
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (GlobalTheory.T.quadraticForm_ideleValues_mem_nhds_one F δ h0) fun a ha => ?_)
  exact Subgroup.mem_sup_right ((hf a).2 ha)
end GlobalTheory.ResEtaFOfPow
