-- Prove2me | solution 1 for PIW.MassDataColumns.map_iotaF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:49:31.118414+00:00
-- url     : https://prove2.me/submissions/770c0dc1-6019-4bd4-8f73-50d025774d11

import Definitions.hex_7d.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
import Theorems.hex_5e.hex_c6.Thm_PIW_MassDataColumns_fin_mat
import Theorems.hex_37.hex_9a.Thm_PIW_MassDataColumns_inclR_comp_sig
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5b.hex_69.Thm_Formalism_L2_SG_AdBridge_toHA_isBridge
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4c.hex_e6.Thm_Formalism_UG_P_bc_mem
import Theorems.hex_20.hex_dc.Thm_Formalism_UG_P_inclE_injective
import Theorems.hex_ae.hex_60.Thm_PIW_AdelClassFin_DictRing_nontrivial
import Theorems.hex_2f.hex_6e.Thm_PI_MassDataKppVolLemmas_Bridge_HA_ext
import Theorems.hex_51.hex_74.Thm_PI_MassDataKppVolLemmas_Bridge_mat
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
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH PI.MassDataKppVolLemmas
open scoped TensorProduct
open Matrix
namespace PIW.MassDataColumns
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (hGF : AdBridgeGF X.B.I) :
    (PoincareSetting.iotaF X u).range.map (hE X hb u).toMonoidHom = GamHA X u := by
  ext y
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨h, ⟨γ, rfl⟩, rfl⟩
    obtain ⟨M, hM, -, hf⟩ := (Subgroup.mem_inf.1 γ.2).1
    show (HA.mat (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (tf X.B.I hb (γ : X.B.I.GA).2) : GL (Fin X.B.I.n) _) ∈
      HFin (Af X.B.I.F) X.B.I.cm.sig X.B.I.J
    refine ⟨M, hM, ?_⟩
    apply Units.ext
    show (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (inclR (F := X.B.I.F) (Af X.B.I.F)) = _
    rw [Bridge_mat, hf, Matrix.map_map]
    congr 1
  · intro hy
    have hy' : (HA.mat (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (y : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) :
        GL (Fin X.B.I.n) _) ∈ HFin (Af X.B.I.F) X.B.I.cm.sig X.B.I.J := hy
    obtain ⟨M, hM, hMy⟩ := Subgroup.mem_map.1 hy'
    let Hf : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J :=
      ⟨Formalism.UG.bc (inclR (F := X.B.I.F) (AF X.B.I.F)) M,
        Formalism.UG.P.bc_mem _ _ _ (inclR_comp_sig (AF X.B.I.F) X.B.I.cm.sig) _ M hM⟩
    have hrat : Hf ∈ ratHA X.B.I := ⟨M, hM, rfl⟩
    rw [← hGF (toHA X.B.I hb) (toHA_isBridge X.B.I hb)] at hrat
    obtain ⟨γ, hγ, hγe⟩ := hrat
    have htf : tf X.B.I hb γ.2 = (y : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) := by
      apply Bridge_HA_ext
      rw [Bridge_mat, ← fin_mat X.B.I hb γ, hγe]
      rw [← hMy]
      show ((M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (inclR (F := X.B.I.F) (AF X.B.I.F))).map
        (tensMap (E := X.B.I.E) (sndA X.B.I.F)) = (M : Matrix _ _ _).map (inclR (F := X.B.I.F) (Af X.B.I.F))
      rw [Matrix.map_map]
      congr 1
    have hγ2 : γ.2 ∈ PoincareSetting.Hfin X u := (mem_Hfin_iff X hb u γ.2).2 (htf ▸ y.2)
    obtain ⟨M', hM', hinf, hfin⟩ := hγ
    have hγ1 : γ.1 ∈ PoincareSetting.Hinf X u := by
      intro v x hx
      have hfix : (M' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ x = x := by
        have h0 := hγ2 x hx
        rw [hfin] at h0
        funext i
        have := PIW.AdelClassFin.DictRing.nontrivial (F := X.B.I.F)
        apply Formalism.UG.P.inclE_injective X.B.I.F X.B.I.E (Af X.B.I.F)
        have h1 := congrFun h0 i
        have h2 := RingHom.map_mulVec (Formalism.UG.inclE (F := X.B.I.F) (E := X.B.I.E) (Af X.B.I.F))
          (M' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) x i
        exact h2.trans h1
      have hPP : X.B.I.P v * (X.B.I.P v)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (X.B.I.P_unit v))
      rw [hinf v]
      simp only [rv]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hPP, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      congr 1
      funext i
      have h3 := RingHom.map_mulVec (X.B.I.φ v) (M' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) x i
      rw [hfix] at h3
      exact h3.symm
    refine ⟨⟨γ.2, hγ2⟩, ⟨⟨γ, Subgroup.mem_inf.2 ⟨⟨M', hM', hinf, hfin⟩, Subgroup.mem_prod.2 ⟨hγ1, hγ2⟩⟩⟩, rfl⟩, ?_⟩
    apply Subtype.ext
    exact htf
end PIW.MassDataColumns
