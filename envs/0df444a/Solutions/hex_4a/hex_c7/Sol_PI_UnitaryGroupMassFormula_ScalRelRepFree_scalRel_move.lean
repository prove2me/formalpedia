-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalRelRepFree.scalRel_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:05:49.727238+00:00
-- url     : https://prove2.me/submissions/56a9b337-af6e-4e92-a64c-9975583bfdfe

import Mathlib
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
import Definitions.hex_67.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_IsScalarRefl
import Theorems.hex_ae.hex_1c.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_X_le_Xplus
import Theorems.hex_98.hex_a7.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_z_eq
import Theorems.hex_73.hex_87.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_Xflag_eq
import Theorems.hex_bb.hex_7c.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_X__001242a929c1
import Theorems.hex_57.hex_a4.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_Hp__e070a68a33f3
import Theorems.hex_e4.hex_03.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_YL
import Theorems.hex_9f.hex_05.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_YL__4856f3b21a1f
import Theorems.hex_37.hex_c0.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_NgX__09fa22b57962
import Theorems.hex_9e.hex_9c.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_sg_move
import Theorems.hex_2f.hex_3d.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_ThP
import Theorems.hex_63.hex_e4.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_orth_beta
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_43.hex_6d.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE__257d80014878
import Theorems.hex_d8.hex_0c.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_orth_anti__a3f59d6cf23b
import Theorems.hex_6c.hex_ab.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE
import Theorems.hex_7c.hex_45.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_Xa_ge
import Theorems.hex_07.hex_06.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_aut_mem
import Theorems.hex_81.hex_1f.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_aut_trans
import Theorems.hex_9b.hex_48.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_Lrep
import Theorems.hex_71.hex_89.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_orth
import Theorems.hex_38.hex_d0.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_sub_XLam
import Theorems.hex_ab.hex_56.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_symm_sub
import Theorems.hex_60.hex_b4.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_symm_sub_XLam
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalRelRepFree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.ScalRelRepFree
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) (g k : ℕ) {T T' : E}
    (F : LFlag S r T) (x y y' : LFlag S r T') (n m : S.V ≃ₗ[E] S.V) (h : DC Λ F y y' n m)
    (hs : PI.ScalRelRepFree.ScalRel Λ g k F x y) : PI.ScalRelRepFree.ScalRel Λ g k F x y' := by
  obtain ⟨β, ⟨hAut, hfl, hz, hI⟩, hs0, hsc⟩ := hs
  let β' : S.V ≃ₗ[E] S.V := (β.trans m).trans n
  have hb' : ∀ v, β' v = n (m (β v)) := fun v => rfl
  have hXβ : (Xsp x).map (β : S.V →ₗ[E] S.V) = Xsp y := by
    rw [← Xa_ge x le_rfl, ← Xa_ge y le_rfl]
    exact hfl r
  have hβo : ∀ v ∈ orth S (Xsp x), β v ∈ orth S (Xsp y) := fun v hv => orth_beta hAut.1 hXβ hv
  have oF : ∀ b ∈ Hp Λ F y', b ∈ orth S (Xsp F) := fun b hb =>
    orth_anti' (PI.UnitaryGroupMassFormula.BetaLUniq.Xsp_le_UUE S Λ hΛ F y') hb
  have oF' : ∀ b ∈ Hp Λ F y, b ∈ orth S (Xsp F) := fun b hb =>
    orth_anti' (PI.UnitaryGroupMassFormula.BetaLUniq.Xsp_le_UUE S Λ hΛ F y) hb
  have oX : ∀ a ∈ Hp Λ F x, a ∈ orth S (Xsp x) := fun a ha =>
    orth_anti' (PI.UnitaryGroupMassFormula.BetaLUniq.Xsp_le_UUE' S Λ hΛ F x) ha
  have hTh : Th Λ F x y' β' = Th Λ F x y β := by
    ext v
    simp only [Th, Submodule.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      obtain ⟨ha, hb, hab, hbb⟩ := (mem_ThP Λ F x y' β' _).mp hp
      refine ⟨(a, n.symm b), (mem_ThP Λ F x y β _).mpr ⟨ha, (mem_Hp' h b).mp hb, ?_, ?_⟩, rfl⟩
      · have e : a - n.symm b = (a - b) - (n.symm b - b) := by abel
        rw [e]
        exact sub_mem hab (nl_symm_sub h.hn (oF b hb))
      · have e : β a - n.symm b = n.symm (β' a - b) - (m (β a) - β a) := by
          rw [hb']; simp
        rw [e]
        exact sub_mem ((mem_X' h).mp hbb) (nl_orth h.hm (hβo a (oX a ha)))
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      obtain ⟨ha, hb, hab, hbb⟩ := (mem_ThP Λ F x y β _).mp hp
      refine ⟨(a, n b), (mem_ThP Λ F x y' β' _).mpr ⟨ha, (mem_Hp' h _).mpr (by simpa using hb), ?_, ?_⟩, rfl⟩
      · have e : a - n b = (a - b) - (n b - b) := by abel
        rw [e]
        exact sub_mem hab (nl_orth h.hn (oF' b hb))
      · rw [mem_X' h]
        have e : n.symm (β' a - n b) = (m (β a) - β a) + (β a - b) := by
          rw [hb']; simp
        rw [e]
        exact add_mem (nl_orth h.hm (hβo a (oX a ha))) hbb
  refine ⟨β', ⟨aut_trans (aut_trans hAut h.hm.1) h.hn.1, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    have hc : (β' : S.V →ₗ[E] S.V) = ((m.trans n : S.V ≃ₗ[E] S.V) : S.V →ₗ[E] S.V).comp (β : S.V →ₗ[E] S.V) := by
      ext v; rfl
    rw [hc, Submodule.map_comp, hfl j, Xflag_eq h j]
  · show n (m (β x.fl.z)) = y'.fl.z
    rw [hz, z_eq h]
  · intro x' hx' l hl
    rw [hI x' hx' l hl, mem_NgX' h g]
    rw [mem_Lrep] at hx' hl
    have d1 : n.symm l - l ∈ NgX Λ g F y :=
      Submodule.mem_sup_left (Submodule.mem_sup_right (nl_symm_sub_XLam h.hn hl.1 hl.2))
    have d2 : m (β x') - β x' ∈ NgX Λ g F y :=
      Submodule.mem_sup_right (nl_sub_XLam h.hm (aut_mem hAut hx'.1) (hβo x' hx'.2))
    have e : n.symm (l - β' x') = (l - β x') + ((n.symm l - l) - (m (β x') - β x')) := by
      rw [hb']; simp only [map_sub, LinearEquiv.symm_apply_apply]; abel
    rw [e, Submodule.add_mem_iff_left _ (sub_mem d1 d2)]
  · show k - finrank E (Th Λ F x y' β') = 1
    rw [hTh]
    exact hs0
  · intro y1 hy1 Y2 hY2 y1' hy1' Y2'' hY2'' h1 h2 al al'
    have hy2 := (mem_YL h Y2).mp hY2
    have hy2'' := (mem_YL' h Y2'').mp hY2''
    have oY2 : Y2 ∈ orth S (Xsp F) := orth_anti' (X_le_Xplus F) (Submodule.mem_inf.mp hY2).2
    have oy1' : y1' ∈ orth S (Xsp x) := orth_anti' (X_le_Xplus x) (Submodule.mem_inf.mp hy1').2
    have k1 : y1 - n.symm Y2 ∈ Xsp F := by
      have e : y1 - n.symm Y2 = (y1 - Y2) - (n.symm Y2 - Y2) := by abel
      rw [e]
      exact sub_mem h1 (nl_symm_sub h.hn oY2)
    have k2 : n.symm Y2'' - β y1' ∈ Xsp y := by
      have e : n.symm Y2'' - β y1' = n.symm (Y2'' - β' y1') + (m (β y1') - β y1') := by
        rw [hb']; simp only [map_sub, LinearEquiv.symm_apply_apply]; abel
      rw [e]
      exact add_mem ((mem_X' h).mp h2) (nl_orth h.hm (hβo y1' oy1'))
    rw [hsc y1 hy1 (n.symm Y2) hy2 y1' hy1' (n.symm Y2'') hy2'' k1 k2 al al']
    exact sg_move h Y2 Y2'' al al'
end PI.UnitaryGroupMassFormula.ScalRelRepFree
