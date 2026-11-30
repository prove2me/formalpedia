-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MeasInfW.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:56:11.983081+00:00
-- url     : https://prove2.me/submissions/b104187c-4755-4854-9e28-924c7ade2e82

import Mathlib
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
import Theorems.hex_dd.hex_b4.Thm_Formalism_L2_SG_Pf_MeasInfW_resEquiv_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5a.hex_d2.Thm_Formalism_L2_SG_Pf_haarOnSet_isHaar_inst
import Theorems.hex_5e.hex_ed.Thm_Formalism_L2_SG_Pf_map_comap_subgroup
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst) {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution (E : I.Ginf ≃ₜ* H) (K : Subgroup H) (S : Set I.Ginf) (hS : ∀ s, E s ∈ K ↔ s ∈ S)
    (hcl : IsClosed S) (μ : Measure I.Ginf) (hμ : IsHaarOnSet I S μ) :
    ∃ ν : Measure K, ν.IsHaarMeasure ∧ Formalism.L2.SG.Measures.amb ν = μ.map E := by
  set S' : Subgroup I.Ginf := K.comap E.toMulEquiv.toMonoidHom with hS'def
  have hSS : (S' : Set I.Ginf) = S := by
    ext s
    exact hS s
  have hcl' : IsClosed (S' : Set I.Ginf) := hSS ▸ hcl
  have hμ' : IsHaarOnSet I (S' : Set I.Ginf) μ := hSS ▸ hμ
  obtain ⟨hHaar, -, -⟩ := Formalism.L2.SG.Pf.haarOnSet_isHaar_inst I S' hcl' μ hμ'
  set μ' := μ.comap ((↑) : S' → I.Ginf) with hμ'def
  set ψ := resEquiv I E K with hψ
  have hψm : Measurable ψ := ψ.continuous.measurable
  have hψsm : Measurable ψ.symm := ψ.symm.continuous.measurable
  set Ψ : S' ≃ᵐ K := ψ.toMeasurableEquiv with hΨ
  have hcoeΨ : (Ψ : S' → K) = ψ := rfl
  refine ⟨μ'.map ψ, ?_, ?_⟩
  · have hmul : ∀ (c : K), (fun y : K => c * y) = ψ ∘ (fun x : S' => ψ.symm c * x) ∘ ψ.symm := by
      intro c
      funext y
      simp only [Function.comp_apply]
      rw [resEquiv_mul, ← hψ, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    have hmeas : ∀ c : K, Measurable (fun y : K => c * y) := by
      intro c
      rw [hmul c]
      exact hψm.comp ((measurable_const_mul _).comp hψsm)
    refine { toIsFiniteMeasureOnCompacts := ⟨fun C hC => ?_⟩,
             toIsMulLeftInvariant := ⟨fun c => ?_⟩,
             toIsOpenPosMeasure := ψ.continuous.isOpenPosMeasure_map ψ.surjective }
    · rw [← hcoeΨ, Ψ.map_apply]
      have : (Ψ : S' → K) ⁻¹' C = ψ.symm '' C := by
        rw [hcoeΨ, Homeomorph.image_symm]
      rw [this]
      exact (hC.image ψ.symm.continuous).measure_lt_top
    · rw [Measure.map_map (hmeas c) hψm]
      have : (fun y : K => c * y) ∘ ψ = ψ ∘ (fun x : S' => ψ.symm c * x) := by
        funext x
        simp only [Function.comp_apply]
        rw [resEquiv_mul, ← hψ, Homeomorph.apply_symm_apply]
      rw [this, ← Measure.map_map hψm (measurable_const_mul _), map_mul_left_eq_self]
  · have hval : Measurable ((↑) : K → H) := measurable_subtype_coe
    have hvalS : Measurable ((↑) : S' → I.Ginf) := measurable_subtype_coe
    have hE : Measurable E := E.continuous.measurable
    show (μ'.map ψ).map ((↑) : K → H) = μ.map E
    rw [Measure.map_map hval hψm]
    have : ((↑) : K → H) ∘ ψ = E ∘ ((↑) : S' → I.Ginf) := rfl
    rw [this, ← Measure.map_map hE hvalS, hμ'def,
      Formalism.L2.SG.Pf.map_comap_subgroup S' hcl' μ hμ'.2.2.1]
end Formalism.L2.SG.Pf.MeasInfW
