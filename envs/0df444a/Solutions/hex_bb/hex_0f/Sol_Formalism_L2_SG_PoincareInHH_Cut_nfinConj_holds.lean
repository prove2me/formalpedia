-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.nfinConj_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:01:08.094232+00:00
-- url     : https://prove2.me/submissions/037bc384-7518-4699-8e46-9e2a72cc915c

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_45.hex_fe.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_fmat
import Theorems.hex_05.hex_0f.Thm_Formalism_L2_SG_PoincareInHH_Cut_hfin_fix
import Theorems.hex_6d.hex_56.Thm_Formalism_L2_SG_PoincareInHH_Cut_hfin_fix_inv
import Theorems.hex_a8.hex_9a.Thm_Formalism_L2_SG_PoincareInHH_Cut_eR_mem_fix
import Theorems.hex_e8.hex_ab.Thm_Formalism_L2_SG_PoincareInHH_Cut_fR_mem_fix
import Theorems.hex_8e.hex_06.Thm_Formalism_L2_SG_PoincareInHH_Cut_zR_mem_fix
import Theorems.hex_cf.hex_f6.Thm_Formalism_L2_SG_PoincareInHH_Cut_nxt_mem_fix
import Theorems.hex_85.hex_65.Thm_Formalism_L2_SG_PoincareInHH_Cut_mulVec_mem_span_of_fix
import Theorems.hex_a6.hex_64.Thm_Formalism_L2_SG_PoincareInHH_Cut_conj_sub_mulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution : NfinConj X u := by
  intro h n hn
  have hfixE : ∀ b, X.B.I.fmat (h : X.B.I.Gf) *ᵥ incl X.B.I (X.eR b) = incl X.B.I (X.eR b) :=
    fun b => hfin_fix X u h _ (eR_mem_fix X u b)
  have hpresI : ∀ T : Set (Fin D.R.rS), ∀ y ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)
      ((fun b => incl X.B.I (X.eR b)) '' T), X.B.I.fmat (h : X.B.I.Gf) *ᵥ y ∈
        Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) ((fun b => incl X.B.I (X.eR b)) '' T) :=
    fun T y hy => mulVec_mem_span_of_fix _ _ (by rintro _ ⟨b, _, rfl⟩; exact hfixE b) y hy
  have hpresR : ∀ y ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range fun b => incl X.B.I (X.eR b)),
      X.B.I.fmat (h : X.B.I.Gf) *ᵥ y ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range fun b => incl X.B.I (X.eR b)) :=
    fun y hy => mulVec_mem_span_of_fix _ _ (by rintro _ ⟨b, rfl⟩; exact hfixE b) y hy
  have hinvfix : ∀ v ∈ fixSet X u, X.B.I.fmat (h : X.B.I.Gf)⁻¹ *ᵥ incl X.B.I v = incl X.B.I v :=
    fun v hv => hfin_fix_inv X u h v hv
  refine ⟨⟨fun a => ?_, ?_, fun y hy => ?_⟩, ?_⟩
  · rw [conj_sub_mulVec, hinvfix _ (eR_mem_fix X u a)]
    exact hpresI _ _ (hn.1 a)
  · rw [conj_sub_mulVec, hinvfix _ (zR_mem_fix X u)]
    exact hpresR _ hn.2.1
  · rw [conj_sub_mulVec]
    refine hpresR _ (hn.2.2 _ fun a => ?_)
    have e1 := hA_fmat X (h : X.B.I.Gf)⁻¹ (incl X.B.I (X.eR a)) y
    rw [hinvfix _ (eR_mem_fix X u a)] at e1
    rw [e1]
    exact hy a
  · simp only [Formalism.L2.SG.HidaSetting.HidaSetting.psiFinU, Formalism.L2.SG.HidaSetting.psiFin]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    calc hA X.B.I (incl X.B.I (X.fR a)) (X.B.I.fmat ((h : X.B.I.Gf) * n * (h : X.B.I.Gf)⁻¹) *ᵥ incl X.B.I (nxt X.eR (X.zR u) a))
        = hA X.B.I (X.B.I.fmat (h : X.B.I.Gf)⁻¹ *ᵥ incl X.B.I (X.fR a))
            (X.B.I.fmat (h : X.B.I.Gf)⁻¹ *ᵥ (X.B.I.fmat ((h : X.B.I.Gf) * n * (h : X.B.I.Gf)⁻¹) *ᵥ incl X.B.I (nxt X.eR (X.zR u) a))) :=
          (hA_fmat X _ _ _).symm
      _ = hA X.B.I (incl X.B.I (X.fR a)) (X.B.I.fmat n *ᵥ incl X.B.I (nxt X.eR (X.zR u) a)) := by
          rw [hinvfix _ (fR_mem_fix X u a), mulVec_mulVec, fmat_mul, fmat_mul, ← mul_assoc, ← mul_assoc,
            fmat_inv_mul, one_mul, ← mulVec_mulVec, hinvfix _ (nxt_mem_fix X u a)]
end Formalism.L2.SG.PoincareInHH.Cut
