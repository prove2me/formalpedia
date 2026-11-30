-- Prove2me | solution 1 for CompanionTheory.RgDsInf.dsInfChar_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:31:41.972241+00:00
-- url     : https://prove2.me/submissions/199c6171-07c1-4921-b98b-82c1d02dbdd0

import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_68.hex_b5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_InfinitesimalCharacters_DsInfCharOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_07.hex_14.Thm_GlobalTheory_CapelliCoef_actU_eq
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.RgDsInf
namespace CompanionTheory.RgDsInf
theorem _root_.solution (hC : CapToGelf) (hG : GlRelUnit) (hM : MapQdet) (hW : CoefWord) (hY : CycEtr)
    (hS : SmoothKFin) (hD : DSIff) (hF : CoefSmooth) (hcap : PI.DSInfCharCap.DSInfCharCap) :
    GlobalTheory.Dec.DSInfChar := by
  intro n ε lam H _ _ σ hlam hds v w hv _
  obtain ⟨hvs, hvs'⟩ := hS n ε lam H σ hlam hds v hv
  have hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ := hds.2.2.1
  let sv : GlobalTheory.SmoothVecMod.smoothVec ε σ := ⟨v, hvs⟩
  refine ⟨hF n ε H σ sv w, fun m g hg => ?_⟩
  have hgelf : GlobalTheory.Dec.gelf ε m (fun g => ⟪w, σ g v⟫_ℂ) g =
      ⟪w, σ g ((Formalism.REAL.etr (fun a b => GlobalTheory.SmoothVecMod.unitAct hσ a b) (m + 1) sv :
        GlobalTheory.SmoothVecMod.smoothVec ε σ) : H)⟫_ℂ := by
    simp only [GlobalTheory.Dec.gelf]
    rw [← hY, LinearMap.sum_apply, Submodule.coe_sum, map_sum, inner_sum]
    exact Finset.sum_congr rfl fun a _ => hW n ε H σ hσ sv w _ g hg
  rw [hgelf]
  rcases n with _ | k
  · simp [Formalism.REAL.etr, GlobalTheory.Dec.gelfVal]
  · have hφ : (fun a b => GlobalTheory.CapelliCoef.freeAct hσ (PI.DSInfCharCap.Egl (k + 1) a b)) =
        fun a b => GlobalTheory.SmoothVecMod.unitAct hσ a b := by
      funext a b
      simp [GlobalTheory.CapelliCoef.freeAct, PI.DSInfCharCap.Egl]
    have hq : ∀ Y : ℂ, Formalism.REAL.qdet (fun a b => GlobalTheory.SmoothVecMod.unitAct hσ a b)
        (Y + (((k + 1 : ℕ) : ℂ) - 1) / 2) sv = Formalism.QuantumDeterminants.capP (fun s => (lam s : ℂ)) Y • sv := by
      intro Y
      apply Subtype.ext
      have h1 := hcap (k + 1) ε lam H σ hlam (hD _ ε lam H σ hds) v hvs' Y
      have h2 := (GlobalTheory.CapelliCoef.actU_eq hσ
        (Formalism.REAL.qdet (PI.DSInfCharCap.Egl (k + 1)) (Y + (((k + 1 : ℕ) : ℂ) - 1) / 2)) sv).symm.trans h1
      rw [(hM _ _ (GlobalTheory.CapelliCoef.freeAct hσ) _ _ _ 0).1, hφ] at h2
      simpa using h2
    rw [hC _ k _ _ sv (hG _ ε H σ hσ) hq (m + 1)]
    simp [sv]
end CompanionTheory.RgDsInf
