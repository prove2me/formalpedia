-- Prove2me | solution 1 for GlobalTheory.ResW.HeckeCT.sum_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:42:39.951478+00:00
-- url     : https://prove2.me/submissions/16238069-1e06-4724-bfc2-5fc60cca2c17

import Mathlib
import Definitions.hex_9e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableAutomorphicSpace
import Definitions.hex_c8.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfIsBaseChange
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainRationalBlockUnipotentGL
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_d3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFundamentalDomainUnipotent
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_9a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorConstantTermSum
import Theorems.hex_72.hex_e8.Thm_GlobalTheory_ResW_HeckeCT_sum_fun
import Theorems.hex_35.hex_33.Thm_GlobalTheory_ResW_HeckeCT_pairMap_bijective
import Theorems.hex_c1.hex_0f.Thm_GlobalTheory_ResW_HeckeCT_tri_satakeGL
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_8b.hex_11.Thm_Formalism_FN_GjScaling_card_compl
import Theorems.hex_cb.hex_6d.Thm_Formalism_UG_P_satake_card_res
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.ResW GlobalTheory.Published
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ResW GlobalTheory.ResW.HeckeCT
open Formalism.UG Formalism.UG.P GlobalTheory.LFun
variable {E : Type} [Field E] [NumberField E] {v : HeightOneSpectrum (𝓞 E)} {ϖ : v.adicCompletion E}
  (hu : IsUnifV E v ϖ)
variable [Fintype (Res hu)]
namespace GlobalTheory.ResW.HeckeCT
theorem _root_.solution {r s N : ℕ} (h : r + s = N) {S : Finset (Fin N)} {S₁ : Finset (Fin r)} {S₂ : Finset (Fin s)}
    (h1 : ∀ a, blkE h (.inl a) ∈ S ↔ a ∈ S₁) (h2 : ∀ a, blkE h (.inr a) ∈ S ↔ a ∈ S₂)
    (F : GL (Fin N) (v.adicCompletion E) → ℂ) (hF : ∀ g m, Tri h g m → F g = F (blk h m)) :
    ∑ c : satakePairs S → Res hu, F (rep hu S c) = (qV E v : ℂ) ^ (S₁.card * (s - S₂.card)) *
      ∑ c₁ : satakePairs S₁ → Res hu, ∑ c₂ : satakePairs S₂ → Res hu, F (blk h (rep hu S₁ c₁, rep hu S₂ c₂)) := by
  have := sum_fun (Equiv.ofBijective _ (pairMap_bijective h h1 h2))
    fun (c₁ : satakePairs S₁ → Res hu) (c₂ : satakePairs S₂ → Res hu) => F (blk h (rep hu S₁ c₁, rep hu S₂ c₂))
  rw [← Nat.card_eq_fintype_card, satake_card_res v _ hu, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin] at this
  rw [← this]
  exact Finset.sum_congr rfl fun c _ => hF _ _ (tri_satakeGL h h1 h2 _ _ _)
end GlobalTheory.ResW.HeckeCT
