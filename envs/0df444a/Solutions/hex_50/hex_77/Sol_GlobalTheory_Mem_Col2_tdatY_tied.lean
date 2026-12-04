-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.tdatY_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:17:56.633478+00:00
-- url     : https://prove2.me/submissions/1f9c2d10-81cb-4bbc-979d-d5e80843a7cb

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_12.hex_83.Thm_GlobalTheory_Mem_Col2_stepY_gam
import Theorems.hex_0f.hex_12.Thm_P2M_GlobalTheory_Mem_Col2_PtY_ext__454b9024bdd1
import Theorems.hex_54.hex_71.Thm_GlobalTheory_Mem_Col2_tdatY_deco
import Theorems.hex_29.hex_82.Thm_GlobalTheory_Mem_Col2_dn_ok_of_res
import Theorems.hex_6d.hex_2a.Thm_GlobalTheory_Mem_Col2_mv_up
import Theorems.hex_9f.hex_d1.Thm_GlobalTheory_Mem_Col2_mv_dn
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_5f.hex_0d.Thm_Formalism_L2_Col_Deco_Ok_dnN_up
import Theorems.hex_01.hex_87.Thm_Formalism_L2_Col_Deco_up_congr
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop) (T : ℕ)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hP : ∀ P : ST, MoveHyp ST SG P)
    (hT : ∀ P : ST, (T : 𝓞 X.E) ∈ P.1.asIdeal ∧ (T : 𝓞 X.E) ∉ P.1.asIdeal ^ 2)
    (hQ : ∀ (P : ST) (w : Q), w.1 ≠ P.1 ∧ w.1 ≠ conjPrime₂ P.1) (hy : ∀ P : ST, y.Off P.1) :
    (tdatY ST T y β Λ Θ pref).Tied T where
  ok b p := by rw [tdatY_deco]; exact p.1.1.deco.2.res _
  Lsh_eq _ _ := rfl
  dnN_eq _ _ _ := rfl
  ker_eq _ _ _ := rfl
  up_deco b p P x hx hf := by
    rw [tdatY_deco, tdatY_deco]
    exact congrArg (Deco.res (Finset.empty_subset _)) (mv_up T p P (hP P) (hT P) (hQ P) (hy P) hx hf).1
  dn_deco b p P g hg := by
    rw [tdatY_deco] at hg
    rw [tdatY_deco, tdatY_deco]
    exact congrArg (Deco.res (Finset.empty_subset _))
      (mv_dn p P (hP P) (hQ P) (hy P) (dn_ok_of_res p.1.1.deco.2 P (hP P) hg)).1
  up_act b γ p P x hx hf := by
    rw [stepY_gam]
    have h1 := mv_up T p P (hP P) (hT P) (hQ P) (hy P) hx hf
    have h2 := mv_up T (γ • p) P (hP P) (hT P) (hQ P) (hy P) (x := γ.1.1 x)
      ((mem_gmap γ.1.1 p.1.1.deco.1.N _).2 (by rw [LinearEquiv.symm_apply_apply]; exact hx))
      (by show p.1.1.deco.1.f P (γ.1.1.symm _) = 1; rw [LinearEquiv.symm_apply_apply]; exact hf)
    refine PtY.ext' (Subtype.ext (h2.1.trans ?_)) (h2.2.1.trans ?_) (h2.2.2.trans ?_)
    · exact (Deco.up_act _ γ.1.2 _ P _ x).trans (congrArg (Deco.act γ.1.1 γ.2.1.1) h1.1.symm)
    · exact congrArg (fun fr : ∀ _ : Q, Sp X.E n ≃ₗ[X.E] Sp X.E n => fun w => γ.1.1 * fr w * ((γ.2.2.1 w)⁻¹).1) h1.2.1.symm
    · exact congrArg (fun Y : Set (Sp X.E n) => (fun v => γ.1.1 v) '' Y) h1.2.2.symm
  dn_act b γ p P g hg := by
    rw [tdatY_deco] at hg
    have hg' := dn_ok_of_res p.1.1.deco.2 P (hP P) hg
    have e : (fun z => g (((stepY ST y β Λ Θ pref).gam b γ⁻¹ : Matrix (Fin n) (Fin n) X.E) *ᵥ z)) = fun z => g (γ.1.1.symm z) :=
      funext fun z => congrArg g (stepY_gam y β Λ Θ pref b γ⁻¹ z)
    rw [e]
    have e2 := Deco.dn_act p.1.1.deco.1 γ.1.2 γ.2.1.1 P g
    have h1 := mv_dn p P (hP P) (hQ P) (hy P) hg'
    have h2 := mv_dn (γ • p) P (hP P) (hQ P) (hy P) (g := fun z => g (γ.1.1.symm z)) (e2 ▸ hg'.act γ.1.2 γ.2.1.1)
    refine PtY.ext' (Subtype.ext (h2.1.trans ?_)) (h2.2.1.trans ?_) (h2.2.2.trans ?_)
    · exact e2.trans (congrArg (Deco.act γ.1.1 γ.2.1.1) h1.1.symm)
    · exact congrArg (fun fr : ∀ _ : Q, Sp X.E n ≃ₗ[X.E] Sp X.E n => fun w => γ.1.1 * fr w * ((γ.2.2.1 w)⁻¹).1) h1.2.1.symm
    · exact congrArg (fun Y : Set (Sp X.E n) => (fun v => γ.1.1 v) '' Y) h1.2.2.symm
  up_congr b p P x x' h := by
    show p.mv (p.1.1.deco.up P (T : 𝓞 X.E) x) = p.mv (p.1.1.deco.up P (T : 𝓞 X.E) x')
    have e := p.1.1.deco.1.up_congr P (T : 𝓞 X.E) h
    congr 1
    unfold DecoSet.up
    generalize p.1.1.deco.1.up P (T : 𝓞 X.E) x = d at e
    subst e
    rfl
  dn_up b p P x hx hf := by
    classical
    have h1 := mv_up T p P (hP P) (hT P) (hQ P) (hy P) hx hf
    have e : (p.1.1.deco.1.up P (T : 𝓞 X.E) x).dn P (p.1.1.deco.1.f P) = p.1.1.deco.1 := by
      refine Deco.ext (p.1.1.deco.2.dnN_up P (hP P) (hT P).1 (hT P).2 hx hf) ?_ rfl
      simp only [Deco.dn, Deco.up, Function.update_idem, Function.update_eq_self]
    have h2 := mv_dn (p.mv (p.1.1.deco.up P (T : 𝓞 X.E) x)) P (hP P) (hQ P) (hy P) (g := p.1.1.deco.1.f P)
      (by rw [h1.1, e]; exact p.1.1.deco.2)
    exact PtY.ext' (Subtype.ext (h2.1.trans (by rw [h1.1, e]))) (h2.2.1.trans h1.2.1) (h2.2.2.trans h1.2.2)
end GlobalTheory.Mem.Col2
