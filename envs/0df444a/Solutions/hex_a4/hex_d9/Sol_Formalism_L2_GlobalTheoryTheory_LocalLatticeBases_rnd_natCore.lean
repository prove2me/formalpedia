-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_natCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:41:37.194134+00:00
-- url     : https://prove2.me/submissions/b9156e54-2fe7-4850-b597-18a4ba64ceeb

import Definitions.hex_a6.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RndLinkAdmTOf
import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_41.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_adelic_value_translate
import Theorems.hex_17.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_embedding_conj_compat
import Theorems.hex_57.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_level_places_not_bad
import Theorems.hex_9d.hex_d3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_chi
import Theorems.hex_11.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_tr_congr
import Theorems.hex_e0.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_tr_tr
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT)
    {g : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) → Fr D i hi → ℂ} (hg : g ∈ AdFun (Tf.cls i hi).lev (embT D))
    (yc yu yd η η' : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (γ γ' : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi)) (κ κ' : (Tf.cls i hi).lev.U)
    (hsup : ∀ v', v' ≠ (Tf.atT.eV v).1 → bc (prV (E := D.host.E) v') η.1 = 1)
    (hsup' : ∀ v', v' ≠ (Tf.atT.eV v).1 → bc (prV (E := D.host.E) v') η'.1 = 1)
    (hU : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ.1 * yu.1 = yc.1 * η.1 * κ.1)
    (hD : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ'.1 * yd.1 = yu.1 * η'.1 * κ'.1)
    (hk : η.1 * κ.1 * η'.1 * κ'.1 ∈ (Tf.cls i hi).lev.U) :
    natTr Tf i hi γ κ (natTr Tf i hi γ' κ' (fun s => g yd ((Tf.val i hi).eY s))) = fun s => g yc ((Tf.val i hi).eY s) := by
  have hχ := rnd_chi (Tf.cls i hi).lev (Tf.atT.eV v).1 (level_places_not_bad Tf.atT v) η η' hsup hsup' κ κ' ⟨_, hk⟩ rfl
  have e0 : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (γ.1 * γ'.1) * yd.1 = yc.1 * (⟨_, hk⟩ : (Tf.cls i hi).lev.U).1 := by
    rw [map_mul, mul_assoc, hD, ← mul_assoc, ← mul_assoc, hU]; simp only; group
  have e3 : yc.1 = bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (γ.1 * γ'.1) * yd.1 * ((⟨_, hk⟩ : (Tf.cls i hi).lev.U)⁻¹ : (Tf.cls i hi).lev.U).1 := by
    rw [e0, InvMemClass.coe_inv]; group
  have hγγ : γ.1 * γ'.1 ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) := (UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi)).mul_mem γ.2 γ'.2
  funext s
  have a3 := adelic_value_translate (Tf.cls i hi).lev (embT D) (fun τ x => embedding_conj_compat D τ x) hg (γ.1 * γ'.1) hγγ yd yc
    (⟨_, hk⟩ : (Tf.cls i hi).lev.U)⁻¹ e3 ((Tf.val i hi).eY s)
  simp only [natTr, Equiv.apply_symm_apply]
  rw [a3, rnd_tr_tr,
    rnd_tr_congr (embT D) (fun τ x => embedding_conj_compat D τ x) (mul_inv_rev γ.1 γ'.1).symm _
      ((UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi)).inv_mem hγγ)]
  rw [map_inv, hχ]
  simp only [mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  ring
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
