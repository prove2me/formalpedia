-- Prove2me | solution 1 for Formalism.L2.G.Model.lo_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:19:22.749599+00:00
-- url     : https://prove2.me/submissions/39d33aa4-9d42-40e0-8bb2-7a9972be6a03

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
import Theorems.hex_ce.hex_86.Thm_Formalism_L2_G_Model_lo_locV_inv
import Theorems.hex_b0.hex_1b.Thm_P2M_Formalism_L2_G_Model_lo_edge_inv__86fbe471399c
import Theorems.hex_01.hex_dd.Thm_Formalism_L2_G_Model_lo_isEdge
import Theorems.hex_6f.hex_b9.Thm_Formalism_L2_G_Model_lo_Re
import Theorems.hex_59.hex_29.Thm_Formalism_L2_G_Model_lo_Nsrc
import Theorems.hex_c0.hex_c7.Thm_Formalism_L2_G_Model_lo_Ntgt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (t D : ℕ) (κ : ℝ) (cStar : ℕ)
    (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (L : Lat G v) (hL : IsLattice (G.P.W v) L)
    (h : LPprimeAt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) t D κ cStar L) :
    LPprimeAt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) t D κ cStar
      (L.map (nt_phi (G.P.W v) A)) := by
  have hid1 : (nt_phi (G.P.W v) A).comp (nt_phi (G.P.W v) A⁻¹) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, nt_phi, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, LinearMap.id_apply]
    rw [Units.mul_inv, Matrix.one_mulVec]
  have hid2 : (nt_phi (G.P.W v) A⁻¹).comp (nt_phi (G.P.W v) A) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, nt_phi, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, LinearMap.id_apply]
    rw [Units.inv_mul, Matrix.one_mulVec]
  have hmm : ∀ S : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v), (S.map (nt_phi (G.P.W v) A)).map (nt_phi (G.P.W v) A⁻¹) = S := by
    intro S; rw [← Submodule.map_comp, hid2, Submodule.map_id]
  have hlat : ∀ S : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v), IsLattice (G.P.W v) S → IsLattice (G.P.W v) (S.map (nt_phi (G.P.W v) A)) := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨(A : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) * g, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact (Matrix.isUnits_det_units A).mul hg
    · unfold colSpan
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2
  obtain ⟨M, e, F, h1, h2, h3, n, hn, u, Mm, hu⟩ := h
  refine ⟨M, fun i => lo_edge G v A (e i), fun i => je_locV G v A (F i),
    fun i => ⟨lo_isEdge G v A (e i) (h1 i).1, ?_⟩, fun i => ?_, fun i e' he' hsrc hne => ?_, n, hn, ?_⟩
  · show (e i).tgt.map (nt_phi (G.P.W v) A) = _
    rw [(h1 i).2]
  · exact lo_Nsrc G v t A (e i).src (h1 i).1.1 (F i) (h2 i)
  · have hE := lo_isEdge G v A⁻¹ e' he'
    have hsrc'' : (lo_edge G v A⁻¹ e').src = (e i).src := by
      show e'.src.map (nt_phi (G.P.W v) A⁻¹) = _
      rw [hsrc]
      exact hmm _
    have hne'' : lo_edge G v A⁻¹ e' ≠ e i := by
      intro heq
      apply hne
      show e' = lo_edge G v A (e i)
      rw [← heq, lo_edge_inv']
    obtain ⟨y, hy, hyF⟩ := h3 i _ hE hsrc'' hne''
    have hR := lo_Re G v A _ hE y hy
    rw [lo_edge_inv'] at hR
    refine ⟨je_locV G v A y, hR, ?_⟩
    show _ = je_locV G v A (F i)
    rw [← hyF]
    simp [LinearMap.lsmul_apply, map_smul]
  · have hAL : (L.map (nt_phi (G.P.W v) A)).map (nt_phi (G.P.W v) A⁻¹) = L := hmm L
    have hLA := hlat L hL
    let T := LinearMap.codRestrict
      (Ntgt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) t (L.map (nt_phi (G.P.W v) A)))
      ((((je_locV G v A⁻¹).dualMap).restrictScalars G.O).comp
        (Ntgt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) t L).subtype)
      (fun ψ => lo_Ntgt G v t A⁻¹ (L.map (nt_phi (G.P.W v) A)) hLA ψ (by rw [hAL]; exact ψ.2))
    refine ⟨T.comp u, Mm, fun x j => ?_⟩
    rw [← hu x j]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    show ((je_locV G v A⁻¹).dualMap (u x : Module.Dual G.Kf (Vsp G.Kf (G.P.lam0 v))))
        (((p : G.Kf) ^ Ar G.P.r (G.P.lam0 v)) • je_locV G v A (F i)) =
      (u x : Module.Dual G.Kf (Vsp G.Kf (G.P.lam0 v))) (((p : G.Kf) ^ Ar G.P.r (G.P.lam0 v)) • F i)
    rw [LinearMap.dualMap_apply, map_smul, lo_locV_inv]
end Formalism.L2.G.Model
