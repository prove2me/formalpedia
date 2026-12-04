-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.gamFinKu_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:40:30.811343+00:00
-- url     : https://prove2.me/submissions/019bfc95-edf4-49b6-9155-0399f28c4096

import Mathlib
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Definitions.hex_a6.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinOrd
import Theorems.hex_94.hex_e0.Thm_Formalism_L2_SG_PoincareInHH_Cut_matE_inclC
import Theorems.hex_37.hex_1c.Thm_Formalism_L2_SG_PoincareInHH_Cut_matE_isomC
import Theorems.hex_b4.hex_18.Thm_Formalism_L2_SG_PoincareInHH_Cut_inclInjC
import Theorems.hex_f3.hex_c6.Thm_Formalism_L2_SG_PoincareInHH_Cut_delta_finOrd
import Theorems.hex_43.hex_85.Thm_Formalism_L2_SG_PoincareInHH_Cut_gam_pow_eq_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hL : LatOfLattice X u) : GamFinKu X u hK := by
  intro h γ hγ
  have hGF : (γ : X.B.I.GA) ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I := (Subgroup.mem_inf.1 γ.2).1
  have hH : (γ : X.B.I.GA).2 ∈ Hfin X u := (Subgroup.mem_prod.1 (Subgroup.mem_inf.1 γ.2).2).2
  have hGF' := hGF
  obtain ⟨γ0, hγ0U, -, hγ0f⟩ := hGF'

  have hincl : ∀ y, incl X.B.I (X.crd (matEC X γ0 y)) =
      X.B.I.fmat (γ : X.B.I.GA).2 *ᵥ incl X.B.I (X.crd y) := by
    intro y
    rw [hγ0f]
    exact matE_inclC X γ0 y
  have hinj : ∀ a b : (VS D).V, incl X.B.I (X.crd a) = incl X.B.I (X.crd b) → a = b := by
    intro a b hab
    apply X.bas.repr.injective
    ext i
    have hi := congrFun hab i
    simp only [Formalism.L2.SG.HidaSetting.incl] at hi
    have h2 := inclInjC X hi
    simp only [Formalism.L2.SG.HidaSetting.HidaSetting.crd, Formalism.L2.SG.HidaSetting.crdOf] at h2
    exact X.ιE.symm.injective h2

  have hfixS : ∀ w ∈ Set.range X.eX ∪ Set.range X.fY ∪ {X.zu u}, matEC X γ0 w = w := by
    intro w hw
    apply hinj
    rw [hincl]
    have hw' : X.crd w ∈ fixSet X u := by
      rcases hw with (⟨a, rfl⟩ | ⟨a, rfl⟩) | hz
      · exact Or.inl (Or.inl ⟨a, rfl⟩)
      · exact Or.inl (Or.inr ⟨a, rfl⟩)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact Or.inr rfl
    exact (show ∀ y ∈ fixSet X u, X.B.I.fmat (γ : X.B.I.GA).2 *ᵥ incl X.B.I y = incl X.B.I y from hH) _ hw'
  have hUfix : ∀ w ∈ Submodule.span D.host.E (Set.range X.eX ∪ Set.range X.fY ∪ {X.zu u}),
      matEC X γ0 w = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hfixS x hx
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]

  obtain ⟨Λ, hΛ, hΛlat⟩ := hL h
  have hk : ((h : X.B.I.Gf) * X.xu u)⁻¹ * (γ : X.B.I.GA).2 * ((h : X.B.I.Gf) * X.xu u) ∈ X.K2 := by
    have e : ((h : X.B.I.Gf) * X.xu u)⁻¹ * (γ : X.B.I.GA).2 * ((h : X.B.I.Gf) * X.xu u)
        = (X.xu u)⁻¹ * ((h⁻¹ * iotaF X u γ * h : Hfin X u) : X.B.I.Gf) * X.xu u := by
      have hi : ((iotaF X u γ : Hfin X u) : X.B.I.Gf) = (γ : X.B.I.GA).2 := rfl
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hi]
      group
    rw [e]
    exact hγ
  have hkK : ∀ x, x ∈ X.B.I.Lf ↔
      X.B.I.fmat (((h : X.B.I.Gf) * X.xu u)⁻¹ * (γ : X.B.I.GA).2 * ((h : X.B.I.Gf) * X.xu u)) *ᵥ x
        ∈ X.B.I.Lf :=
    (show _ ∈ X.B.I.Kset ∧ _ from hk).1
  have hmemΛ : ∀ v, v ∈ Λ ↔
      X.B.I.fmat ((h : X.B.I.Gf) * X.xu u)⁻¹ *ᵥ incl X.B.I (X.crd v) ∈ X.B.I.Lf := by
    intro v
    rw [← SetLike.mem_coe, hΛ]
    all_goals exact Iff.rfl
  have hfm : X.B.I.fmat ((h : X.B.I.Gf) * X.xu u)⁻¹ * X.B.I.fmat (γ : X.B.I.GA).2 =
      X.B.I.fmat (((h : X.B.I.Gf) * X.xu u)⁻¹ * (γ : X.B.I.GA).2 * ((h : X.B.I.Gf) * X.xu u)) *
        X.B.I.fmat ((h : X.B.I.Gf) * X.xu u)⁻¹ := by
    have hmul : ∀ a b : X.B.I.Gf, X.B.I.fmat (a * b) = X.B.I.fmat a * X.B.I.fmat b :=
      fun a b => by first | rfl | simp
    rw [← hmul, ← hmul]
    congr 1
    group
  have hδΛ : ∀ v, matEC X γ0 v ∈ Λ ↔ v ∈ Λ := by
    intro v
    rw [hmemΛ, hmemΛ, hincl, Matrix.mulVec_mulVec, hfm, ← Matrix.mulVec_mulVec]
    exact (hkK _).symm

  obtain ⟨m, hm, hδm⟩ := delta_finOrd X u (matEC X γ0) (matE_isomC X γ0 hγ0U) hUfix Λ hΛlat hδΛ
  have hγm : (γ : X.B.I.GA) ^ m = 1 := gam_pow_eq_one X γ hGF (matEC X γ0) hincl m hδm
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, Subtype.ext (by simpa using hγm)⟩
end Formalism.L2.SG.PoincareInHH.Cut
