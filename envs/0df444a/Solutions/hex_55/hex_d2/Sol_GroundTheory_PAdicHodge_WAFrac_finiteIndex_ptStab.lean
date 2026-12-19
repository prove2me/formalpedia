-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.finiteIndex_ptStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:22:29.083951+00:00
-- url     : https://prove2.me/submissions/bbc9a4a3-3bff-424b-a918-a3957bd7b9ca

import Mathlib
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Theorems.hex_38.hex_32.Thm_GroundTheory_PAdicHodge_WAFrac_list_prod_dvd_of_pairwise
import Theorems.hex_16.hex_73.Thm_GroundTheory_PAdicHodge_WAFrac_isDenPt_galPt
import Theorems.hex_93.hex_6f.Thm_GroundTheory_PAdicHodge_WAFrac_ptRadBig
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_a2.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annIoc
import Theorems.hex_77.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annRadOf
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b1.hex_f7.Thm_GroundTheory_PAdicHodge_TeichLift_coreVal_coreOf
import Theorems.hex_f7.hex_ea.Thm_GroundTheory_PAdicHodge_TeichLift_exists_bezout_ann
import Theorems.hex_78.hex_a9.Thm_GroundTheory_PAdicHodge_TeichLift_length_le_of_prod_dvd
import Theorems.hex_d0.hex_0d.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_bcrisToAnn_pos
import Theorems.hex_2a.hex_d5.Thm_GroundTheory_PAdicHodge_WAFrac_isDomain_bCrisPlus
import Theorems.hex_1a.hex_e8.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_mem_int
import Theorems.hex_6d.hex_7d.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_mul
import Theorems.hex_6a.hex_0f.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_one
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_77.hex_0c.Thm_P2M_GroundTheory_PAdicHodge_WAFrac_annEval__Ann_ne_zero_78f210b90a0e
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annIoc
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annRadOf
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coreVal_coreOf
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {a b : BCrisPlus ℂ_[p] p}
  (hrel : ∀ σ : Gal(PadicAlgCl p/K), σ • a * b - a * σ • b =
    algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (kummerC hε hζ σ : ℚ_[p]) * periodTPlus hε * σ • b * b)
set_option maxHeartbeats 3200000
include hrel
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (hb : b ≠ 0) {P : (𝓣).Pt} (hP : IsDenPt a b P)
    (hr : (p : ℝ)⁻¹ < (𝓣).ptRad P.1 ∧ (𝓣).ptRad P.1 < radTwo p) :
    (ptStab (K := K) P.1).FiniteIndex := by
  have := isDomain_bCrisPlus (p := p)
  set w := bcrisToAnn (ρ0 := radBig (p := p)) hσSmall b with hwdef
  have hw : ∀ r, 0 < (𝓣).annNorm _ _ r w := annNorm_bcrisToAnn_pos hσSmall hb
  set rr : AnnRad (radBig (p := p)) radSmall := ⟨(𝓣).ptRad P.1, ptRadBig P hr⟩
  have hab : ((annIn (radBig (p := p)) radSmall : AnnRad _ _) : ℝ) < rr := hr.1
  have hcd : (rr : ℝ) < (annOut (radBig (p := p)) radSmall : AnnRad _ _) := hr.2

  have hbI : b ∈ denSet a b := ⟨a, mul_comm b a⟩
  have key : ∀ (n : ℕ) (g : Fin n → Gal(PadicAlgCl p/K)),
      (∀ i j, i ≠ j → (g j)⁻¹ * g i ∉ ptStab (K := K) P.1) →
      ((List.finRange n).map fun i => galPt (g i) P).length ≤ ((List.finRange n).map fun i => galPt (g i) P).length
        ∧ (((List.finRange n).map fun i => galPt (g i) P).length : ℝ) ≤
        (Real.log ((𝓣).annNorm _ _ (annOut _ _) w) - Real.log ((𝓣).annNorm _ _ rr w)) /
          (Real.log (annOut (radBig (p := p)) radSmall : AnnRad _ _) - Real.log rr) -
        (Real.log ((𝓣).annNorm _ _ rr w) - Real.log ((𝓣).annNorm _ _ (annIn _ _) w)) /
          (Real.log rr - Real.log (annIn (radBig (p := p)) radSmall : AnnRad _ _)) := by
    intro n g hg
    refine ⟨le_rfl, (𝓣).length_le_of_prod_dvd w hw _ rr rr _ hab le_rfl hcd _ ?_ ?_⟩
    · intro Q hQ
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ
      rw [ptRad_galPt]; exact ⟨le_rfl, le_rfl⟩
    · rw [List.map_map]
      refine list_prod_dvd_of_pairwise _ _ (fun i _ => isDenPt_galPt hε hζ hrel hb hP (g i) b hbI) ?_
      refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hij => ?_
      set Qi := galPt (g i) P
      set Qj := galPt (g j) P
      have hri : (𝓣).ptRad Qi.1 ∈ Set.Icc ((radSmall (p := p) : Set.Ioc (0 : ℝ) _) : ℝ) (radBig (p := p)) := by
        rw [ptRad_galPt]; exact ptRadBig P hr
      have hne : (𝓣).annEval Qi.2 hri ((𝓣).ξAnn (ρ0 := radBig (p := p)) (σ0 := radSmall) Qj.1) ≠ 0 := by
        refine annEval_ξAnn_ne_zero hri (by rw [ptRad_galPt, ptRad_galPt]) ?_
        rintro ⟨u, hu, hQ⟩
        refine hg j i (Ne.symm hij) ⟨⟨(galIso (g i)⁻¹).ψ u, galIso_mem_int _ u.2⟩, ?_, ?_⟩
        · obtain ⟨w', hw'⟩ := hu.exists_right_inv
          refine isUnit_iff_exists_inv.2 ⟨⟨(galIso (g i)⁻¹).ψ w', galIso_mem_int _ w'.2⟩, Subtype.ext ?_⟩
          have := congrArg (fun x : (𝓣).int => (galIso (g i)⁻¹).ψ (x : WC p)) hw'
          simp only [Subring.coe_mul, map_mul, Subring.coe_one, map_one] at this
          simpa using this
        · have h1 := congrArg (fun x : (𝓣).int => (galIso (g i)⁻¹).ψ (x : WC p)) hQ
          simp only [Subring.coe_mul, map_mul] at h1
          show (galIso ((g i)⁻¹ * g j)).ψ (P.1 : WC p) = _
          rw [galIso_mul, TeichLift.TeichIso.comp_ψ]
          have e1 : (galIso (g i)⁻¹).ψ ((galIso (g i)).ψ (P.1 : WC p)) = P.1 := by
            rw [← TeichLift.TeichIso.comp_ψ, ← galIso_mul, inv_mul_cancel, galIso_one]; rfl
          change (galIso (g i)⁻¹).ψ ((galIso (g j)).ψ (P.1 : WC p)) =
            (galIso (g i)⁻¹).ψ (u : WC p) * (galIso (g i)⁻¹).ψ ((galIso (g i)).ψ (P.1 : WC p)) at h1
          rw [h1, e1]
      obtain ⟨α, β, hαβ⟩ := (𝓣).exists_bezout_ann Qi.2 hri hne
      exact ⟨α, β, hαβ⟩

  have hfin : Finite (Gal(PadicAlgCl p/K) ⧸ ptStab (K := K) P.1) := by
    by_contra hinf
    have : Infinite (Gal(PadicAlgCl p/K) ⧸ ptStab (K := K) P.1) := not_finite_iff_infinite.1 hinf
    set e := Infinite.natEmbedding (Gal(PadicAlgCl p/K) ⧸ ptStab (K := K) P.1)
    set Bd := (Real.log ((𝓣).annNorm _ _ (annOut _ _) w) - Real.log ((𝓣).annNorm _ _ rr w)) /
          (Real.log (annOut (radBig (p := p)) radSmall : AnnRad _ _) - Real.log rr) -
        (Real.log ((𝓣).annNorm _ _ rr w) - Real.log ((𝓣).annNorm _ _ (annIn _ _) w)) /
          (Real.log rr - Real.log (annIn (radBig (p := p)) radSmall : AnnRad _ _))
    set n := ⌈Bd⌉₊ + 1
    set g : Fin n → Gal(PadicAlgCl p/K) := fun i => Quotient.out (e i)
    have hg : ∀ i j, i ≠ j → (g j)⁻¹ * g i ∉ ptStab (K := K) P.1 := by
      intro i j hij hmem
      have h1 : (QuotientGroup.mk (g j) : Gal(PadicAlgCl p/K) ⧸ ptStab (K := K) P.1) = QuotientGroup.mk (g i) :=
        QuotientGroup.eq.2 hmem
      have h2 : e j = e i := by
        have hj : (QuotientGroup.mk (g j) : Gal(PadicAlgCl p/K) ⧸ ptStab (K := K) P.1) = e j :=
          Quotient.out_eq (e j)
        have hi : (QuotientGroup.mk (g i) : Gal(PadicAlgCl p/K) ⧸ ptStab (K := K) P.1) = e i :=
          Quotient.out_eq (e i)
        rw [← hj, ← hi, h1]
      exact hij (Fin.ext (e.injective h2).symm)
    have hk := (key n g hg).2
    rw [List.length_map, List.length_finRange] at hk
    have : (n : ℝ) > Bd := by
      have := Nat.le_ceil Bd
      push_cast [n]; linarith
    linarith
  exact Subgroup.finiteIndex_of_finite_quotient
end GroundTheory.PAdicHodge.WAFrac
