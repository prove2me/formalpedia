-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.column_lattice_representatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:13:33.552155+00:00
-- url     : https://prove2.me/submissions/e02dff37-34bb-4225-943f-7293e8bc1633

import Mathlib
import Definitions.hex_ae.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsB
import Definitions.hex_63.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsColLatRepS
import Theorems.hex_fd.hex_77.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_gamIsom
import Theorems.hex_9e.hex_98.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_one_mem_stabF
import Theorems.hex_a7.hex_af.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_gmap_one
import Theorems.hex_14.hex_14.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_fmat_mul
import Theorems.hex_a1.hex_1d.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_fmat_inv_mul
import Theorems.hex_72.hex_23.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_kset_iff
import Theorems.hex_66.hex_ab.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_kset_inv_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ColLatRepSPf
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u : D.what₂.Word}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.NormSteps
theorem _root_.solution (cs : ColSys X u what₂) (hK : X.LevelSubgroupCharacter) (hR : IsRowReps D (X.Fu u) what₂) :
    ColLatRepS cs hK := by
  intro q h ρ γ κ hc hh
  obtain ⟨g, hg, hgc⟩ := gamIsom X u γ

  have h1 : ∀ y, y ∈ q.1 ↔
      X.B.I.fmat ((h : X.B.I.Gf) * X.xu u)⁻¹ *ᵥ incl X.B.I (X.crd y) ∈ X.B.I.Lf := by
    intro y
    have e := cs.lat_eq (cs.base q.1) y
    rw [cs.base_lam q.1 q.2] at e
    rw [e]
    have ec : ((cs.h (cs.base q.1) : X.B.I.Gf) * X.xu u)⁻¹ =
        colDS (cs.h (cs.base q.1)) h * ((h : X.B.I.Gf) * X.xu u)⁻¹ := by
      unfold colDS
      group
    rw [ec, fmat_mul, ← Matrix.mulVec_mulVec]
    exact kset_iff X hc _

  have hk : (X.xu u)⁻¹ * (κ : X.B.I.Gf) * X.xu u ∈ X.B.I.Kset := (κ.2 : _ ∈ X.K2).1
  have hginv : ∀ y, X.B.I.fmat ((γ : X.B.I.GA).2)⁻¹ *ᵥ incl X.B.I (X.crd y) =
      incl X.B.I (X.crd (g.symm y)) := by
    intro y
    have h2 := hgc (g.symm y)
    rw [g.apply_symm_apply] at h2
    rw [h2, Matrix.mulVec_mulVec, fmat_inv_mul, Matrix.one_mulVec]
  have egrp : ((h : X.B.I.Gf) * X.xu u)⁻¹ =
      ((X.xu u)⁻¹ * (κ : X.B.I.Gf) * X.xu u)⁻¹ *
        (((cs.h ρ : X.B.I.Gf) * X.xu u)⁻¹ * ((γ : X.B.I.GA).2)⁻¹) := by
    rw [hh]
    show ((γ : X.B.I.GA).2 * (cs.h ρ : X.B.I.Gf) * (κ : X.B.I.Gf) * X.xu u)⁻¹ = _
    group

  have h2 : ∀ y, y ∈ Formalism.HermitianLatticesTheory.gmap g (cs.lamOf ρ) ↔ y ∈ q.1 := by
    intro y
    have hmap : y ∈ Formalism.HermitianLatticesTheory.gmap g (cs.lamOf ρ) ↔ g.symm y ∈ cs.lamOf ρ := by
      simp only [Formalism.HermitianLatticesTheory.gmap, Submodule.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨g.symm y, hy, by simp⟩
    rw [hmap, cs.lat_eq ρ, h1, egrp, fmat_mul, ← Matrix.mulVec_mulVec, kset_inv_iff X hk, fmat_mul,
      ← Matrix.mulVec_mulVec, hginv]
  have heq : Formalism.HermitianLatticesTheory.gmap g (cs.lamOf ρ) = q.1 := by
    ext y
    exact h2 y
  exact (hR.2 q.1 (hR.1 q.1 q.2)).unique ⟨cs.lam_mem ρ, g, hg, heq⟩
    ⟨q.2, 1, one_mem_stabF X u, gmap_one q.1⟩
end Formalism.L2.SG.Pf.NormSteps
