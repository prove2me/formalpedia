-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IdCellInSW.isIdF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:40:06.530552+00:00
-- url     : https://prove2.me/submissions/240b89de-6b8c-4257-8bd9-33980509f511

import Mathlib
import Definitions.hex_16.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_AlgIdentity
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_55.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TermIdIffInSOf
import Theorems.hex_87.hex_cf.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_coef_expand
import Theorems.hex_e9.hex_c1.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_coef_add
import Theorems.hex_95.hex_86.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_coef_smul
import Theorems.hex_00.hex_de.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_coef_e
import Theorems.hex_1c.hex_40.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_e_mem_X
import Theorems.hex_2c.hex_fa.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_X_iso
import Theorems.hex_06.hex_0a.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_XS_coef
import Theorems.hex_8a.hex_a5.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_smul_e_mem_XS
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_e9.Thm_Formalism_L2_SG_FourParts_z_mem_orth
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_e8.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_core
import Theorems.hex_9b.hex_99.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_xa_le_of
import Theorems.hex_d9.hex_79.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_xa_mono
import Theorems.hex_ba.hex_71.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_xa_r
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IdCellInSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.IdCellInSW
theorem _root_.solution (D : D7) (hθ : TraceOne D) {u u' : D.what₂.Word}
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hΛ : IsRowLat D F0 Λ) (F' : LFlag (hS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    (hP : PD D Λ (lf D F0) u' F') (hin : InSF (lf D F0) F') : IsIdF Λ (lf D F0) F' := by
  obtain ⟨θ, hθ⟩ := hθ
  obtain ⟨_, ⟨hlat, hU, _, _⟩, hXS⟩ := hΛ
  obtain ⟨_, _, _, hXS'⟩ := hP

  have hle : ∀ k, F0.Xa k ≤ F'.fl.Xa k := PI.UnitaryGroupMassFormula.InSRelevantW.xa_le_of hin.1
  have hin' : ∀ a : Fin D.R.rS, F0.e a - F'.fl.e a ∈ F'.fl.Xa a.val := fun a => by
    rw [← neg_sub]
    exact Submodule.neg_mem _ (hle _ (hin.1 a))
  have hle' : ∀ k, F'.fl.Xa k ≤ F0.Xa k := PI.UnitaryGroupMassFormula.InSRelevantW.xa_le_of hin'
  have hXX : F'.fl.X = F0.X := by
    rw [← PI.UnitaryGroupMassFormula.InSRelevantW.xa_r F'.fl, ← PI.UnitaryGroupMassFormula.InSRelevantW.xa_r F0]
    exact le_antisymm (hle' _) (hle _)
  have hXΛ : ∀ y ∈ Λ, y ∈ F0.X → y ∈ XS D F0 := fun y hy hyX => by
    rw [← hXS]
    exact ⟨hy, hyX⟩
  have hXΛ' : ∀ y ∈ Λ, y ∈ F0.X → y ∈ XS D F'.fl := fun y hy hyX => by
    rw [← hXS']
    refine ⟨hy, ?_⟩
    show y ∈ F'.fl.X
    rw [hXX]
    exact hyX
  have hXSΛ : ∀ y ∈ XS D F0, y ∈ Λ := fun y hy => by
    rw [← hXS] at hy
    exact hy.1
  have hXSΛ' : ∀ y ∈ XS D F'.fl, y ∈ Λ := fun y hy => by
    rw [← hXS'] at hy
    exact hy.1
  have he' : ∀ a, F'.fl.e a ∈ F0.X := fun a => hXX ▸ e_mem_X F'.fl a
  obtain ⟨n, hnisom, hngmap, hne, hnperp⟩ :=
    core (VS D).hT (VS D).herm (VS D).nondeg Λ hlat.fg hlat.span_eq_top hU F0.X (X_iso F0)
      F0.e F'.fl.e (e_mem_X F0) he'
      (fun a x => F0.coefX x a) (fun a x => F'.fl.coefX x a)
      (fun x hx => coef_expand F0 x hx) (fun x hx => coef_expand F'.fl x (hXX ▸ hx))
      (fun a x hx y hy => coef_add F0 a x hx y hy)
      (fun a x hx y hy => coef_add F'.fl a x (hXX ▸ hx) y (hXX ▸ hy))
      (fun a t x hx => coef_smul F0 a t x hx) (fun a t x hx => coef_smul F'.fl a t x (hXX ▸ hx))
      (fun a b => coef_e F0 a b) (fun a b => coef_e F'.fl a b)
      (Jd D)
      (fun a t ht => ⟨hXSΛ _ (smul_e_mem_XS F0 a t ht), hXSΛ' _ (smul_e_mem_XS F'.fl a t ht)⟩)
      (fun x hx hxX a => ⟨(XS_coef F0 x (hXΛ x hx hxX)).2 a, (XS_coef F'.fl x (hXΛ' x hx hxX)).2 a⟩)
      θ hθ
  have hperp : ∀ x ∈ orth (VS D) (Xsp (lf D F0)), n x - x ∈ Xsp (lf D F0) := by
    intro x hx
    refine hnperp x fun y hy => ?_
    simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    exact hx y hy
  refine ⟨n, ⟨⟨hnisom, hngmap⟩, ?_, hperp⟩, hne, ?_⟩
  · intro j x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      have hi' : i.val < j + 1 := hi
      show n (F0.e i) - F0.e i ∈ F0.Xa j
      rw [hne i]
      exact PI.UnitaryGroupMassFormula.InSRelevantW.xa_mono F0 (Nat.lt_succ_iff.1 hi') (hin.1 i)
    | zero => simp
    | add y w _ _ hy hw =>
      have e : n (y + w) - (y + w) = (n y - y) + (n w - w) := by rw [map_add]; abel
      rw [e]
      exact Submodule.add_mem _ hy hw
    | smul t y _ hy =>
      have e : n (t • y) - t • y = t • (n y - y) := by rw [map_smul, smul_sub]
      rw [e]
      exact Submodule.smul_mem _ t hy
  · have h1 := hperp _ (z_mem_orth (lf D F0))
    have e : n (lf D F0).fl.z - F'.fl.z = (n (lf D F0).fl.z - (lf D F0).fl.z) - (F'.fl.z - (lf D F0).fl.z) := by
      abel
    rw [e]
    exact Submodule.sub_mem _ h1 hin.2
end PI.UnitaryGroupMassFormula.IdCellInSW
