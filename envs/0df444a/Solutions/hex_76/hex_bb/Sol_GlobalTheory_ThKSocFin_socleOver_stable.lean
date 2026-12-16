-- Prove2me | solution 1 for GlobalTheory.ThKSocFin.socleOver_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:36:25.232605+00:00
-- url     : https://prove2.me/submissions/b748c2e0-99f2-41a8-8269-2293f249b946

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_6a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponents
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_fd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingGlobal
import Theorems.hex_4d.hex_2a.Thm_GlobalTheory_ThKSocFin_isSimpleOver_map
import Theorems.hex_04.hex_df.Thm_GlobalTheory_ThKSocFin_commute_of_at
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_T_theta_action_exists
import Theorems.hex_d0.hex_27.Thm_GlobalTheory_ThKLocSS_le_socleOver
import Theorems.hex_07.hex_b6.Thm_GlobalTheory_ThKLocSS_le_socleOver_of_simple
import Theorems.hex_51.hex_3b.Thm_GlobalTheory_ThKLocSS_opStable_opsAt_iff
import Theorems.hex_9a.hex_78.Thm_GlobalTheory_ThKPolFin_polData_stable
import Theorems.hex_e9.hex_93.Thm_GlobalTheory_ThK_RealUniq_isPair_V
import Theorems.hex_34.hex_77.Thm_GlobalTheory_ThetaFacCompl_inv_mem_UAt
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
noncomputable section
open GlobalTheory GlobalTheory.ThKSocFin
open GlobalTheory.ThKLocSS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : ℕ} {W : Spc F E d}
namespace GlobalTheory.ThKSocFin
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B G X om om' → ∀ N, GlobalTheory.ThetaFac.IsMaxTh B om (GlobalTheory.ThK.PolData B G.M) N → (∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, G.M.I om Ψ = 0 → Ψ ∈ N) → ∀ v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F, ∀ w : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F, ∀ h ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ G.W (GlobalTheory.AdelicU.evFin F w), ∀ Φ ∈ GlobalTheory.ThKLocSS.socleOver (GlobalTheory.ThKLocSS.opsAt om v) N (GlobalTheory.ThK.PolData B G.M), om (1, h) Φ ∈ GlobalTheory.ThKLocSS.socleOver (GlobalTheory.ThKLocSS.opsAt om v) N (GlobalTheory.ThK.PolData B G.M) := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' hT N hN _ v w h hh Φ hΦ
  have hA : ActsEx := GlobalTheory.T.theta_action_exists hK.base
  have hP := GlobalTheory.ThK.RealUniq.isPair_V hT
  have hD : ∀ Ψ ∈ PolData B G.M, om (1, h) Ψ ∈ PolData B G.M := fun Ψ hΨ =>
    GlobalTheory.ThKPolFin.polData_stable hA B G.M hP w h hh Ψ hΨ
  have hNf : ∀ x ∈ N, om (1, h) x ∈ N := hN.stab.fin w h hh
  have hNg : ∀ x ∈ N, om (1, h⁻¹) x ∈ N := hN.stab.fin w h⁻¹ (GlobalTheory.ThetaFacCompl.inv_mem_UAt _ hh)
  suffices key : socleOver (opsAt om v) N (PolData B G.M) ≤
      (socleOver (opsAt om v) N (PolData B G.M)).comap (om (1, h)) from key hΦ
  refine sup_le (fun x hx => le_socleOver _ _ _ (hNf x hx)) (sSup_le ?_)
  rintro S ⟨hSD, hS⟩
  by_cases hvw : w = v
  · subst hvw
    intro x hx
    exact le_socleOver_of_simple _ hSD hS ((opStable_opsAt_iff om w S).1 hS.2.1 h hh x hx)
  · have hfg : ∀ x, om (1, h) (om (1, h⁻¹) x) = x := fun x => by
      rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one, mul_inv_cancel, Prod.mk_one_one, map_one,
        Module.End.one_apply]
    have hgf : ∀ x, om (1, h⁻¹) (om (1, h) x) = x := fun x => by
      rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one, inv_mul_cancel, Prod.mk_one_one, map_one,
        Module.End.one_apply]
    have hcomm : ∀ g ∈ UAt σ G.W (evFin F w), ∀ t ∈ opsAt om v, ∀ x, t (om (1, g) x) = om (1, g) (t x) := by
      rintro g hg _ ⟨h', hh', rfl⟩ x
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk,
        commute_of_at hvw hg hh']
    have hS' := isSimpleOver_map (om (1, h)) (om (1, h⁻¹)) hfg hgf hNf hNg (hcomm h hh)
      (hcomm h⁻¹ (GlobalTheory.ThetaFacCompl.inv_mem_UAt _ hh)) hS
    have hSD' : S.map (om (1, h)) ≤ PolData B G.M := by
      rintro _ ⟨y, hy, rfl⟩
      exact hD y (hSD hy)
    exact Submodule.map_le_iff_le_comap.1 (le_socleOver_of_simple _ hSD' hS')
end GlobalTheory.ThKSocFin
