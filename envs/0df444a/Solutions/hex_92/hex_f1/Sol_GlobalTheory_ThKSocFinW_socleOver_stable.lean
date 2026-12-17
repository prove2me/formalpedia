-- Prove2me | solution 1 for GlobalTheory.ThKSocFinW.socleOver_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:41:28.41015+00:00
-- url     : https://prove2.me/submissions/98aa4c95-16d8-483e-9ece-40f8b5db2da8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_fd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingGlobal
import Definitions.hex_8e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDataLocalIdentityReal
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_T_matched_pair_theta_exists_data
import Theorems.hex_d0.hex_27.Thm_GlobalTheory_ThKLocSS_le_socleOver
import Theorems.hex_07.hex_b6.Thm_GlobalTheory_ThKLocSS_le_socleOver_of_simple
import Theorems.hex_51.hex_3b.Thm_GlobalTheory_ThKLocSS_opStable_opsAt_iff
import Theorems.hex_04.hex_df.Thm_GlobalTheory_ThKSocFin_commute_of_at
import Theorems.hex_4d.hex_2a.Thm_GlobalTheory_ThKSocFin_isSimpleOver_map
import Theorems.hex_34.hex_77.Thm_GlobalTheory_ThetaFacCompl_inv_mem_UAt
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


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
noncomputable section
open GlobalTheory GlobalTheory.ThKSocFinW
open GlobalTheory.ThKLocSS GlobalTheory.ThKSocFin
namespace GlobalTheory.ThKSocFinW
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → ∀ N, GlobalTheory.ThetaFac.IsMaxTh B om' (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) N → ∀ v : Pl F, ∀ w : Pl F, ∀ h ∈ UAt σ G.W (GlobalTheory.AdelicU.evFin F w), ∀ Φ ∈ GlobalTheory.ThKLocSS.socleOver (GlobalTheory.ThKLocSS.opsAt om' v) N (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁), om' (1, h) Φ ∈ GlobalTheory.ThKLocSS.socleOver (GlobalTheory.ThKLocSS.opsAt om' v) N (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' R Rf hM N hN v w h hh Φ hΦ
  set D := GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁ with hDdef
  have hD : ∀ Ψ ∈ D, om' (1, h) Ψ ∈ D := fun Ψ hΨ =>
    (GlobalTheory.T.matched_pair_theta_exists_data hK F E σ B a a' G X om om' R Rf hM).1 w h hh Ψ hΨ
  have hNf : ∀ x ∈ N, om' (1, h) x ∈ N := hN.stab.fin w h hh
  have hNg : ∀ x ∈ N, om' (1, h⁻¹) x ∈ N := hN.stab.fin w h⁻¹ (GlobalTheory.ThetaFacCompl.inv_mem_UAt _ hh)
  suffices key : socleOver (opsAt om' v) N D ≤
      (socleOver (opsAt om' v) N D).comap (om' (1, h)) from key hΦ
  refine sup_le (fun x hx => le_socleOver _ _ _ (hNf x hx)) (sSup_le ?_)
  rintro S ⟨hSD, hS⟩
  by_cases hvw : w = v
  · subst hvw
    intro x hx
    exact le_socleOver_of_simple _ hSD hS ((opStable_opsAt_iff om' w S).1 hS.2.1 h hh x hx)
  · have hfg : ∀ x, om' (1, h) (om' (1, h⁻¹) x) = x := fun x => by
      rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one, mul_inv_cancel, Prod.mk_one_one, map_one,
        Module.End.one_apply]
    have hgf : ∀ x, om' (1, h⁻¹) (om' (1, h) x) = x := fun x => by
      rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one, inv_mul_cancel, Prod.mk_one_one, map_one,
        Module.End.one_apply]
    have hcomm : ∀ g ∈ UAt σ G.W (evFin F w), ∀ t ∈ opsAt om' v, ∀ x, t (om' (1, g) x) = om' (1, g) (t x) := by
      rintro g hg _ ⟨h', hh', rfl⟩ x
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk,
        commute_of_at hvw hg hh']
    have hS' := GlobalTheory.ThKSocFin.isSimpleOver_map (om' (1, h)) (om' (1, h⁻¹)) hfg hgf hNf hNg (hcomm h hh)
      (hcomm h⁻¹ (GlobalTheory.ThetaFacCompl.inv_mem_UAt _ hh)) hS
    have hSD' : S.map (om' (1, h)) ≤ D := by
      rintro _ ⟨y, hy, rfl⟩
      exact hD y (hSD hy)
    exact Submodule.map_le_iff_le_comap.1 (le_socleOver_of_simple _ hSD' hS')
end GlobalTheory.ThKSocFinW
