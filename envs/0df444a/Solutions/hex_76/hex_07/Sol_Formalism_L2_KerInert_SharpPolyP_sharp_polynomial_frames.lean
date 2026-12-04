-- Prove2me | solution 1 for Formalism.L2.KerInert.SharpPolyP.sharp_polynomial_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:16:13.438123+00:00
-- url     : https://prove2.me/submissions/794a295b-7ccf-4c2d-a90e-fa36b8cf184b

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Theorems.hex_ee.hex_ab.Thm_Formalism_L2_KerInert_SharpPolyP_sp_eval_frDet
import Theorems.hex_4d.hex_51.Thm_Formalism_L2_KerInert_SharpPolyP_sp_det_bor
import Theorems.hex_00.hex_55.Thm_Formalism_L2_KerInert_SharpPolyP_sp_bor_det_ne
import Theorems.hex_ce.hex_c8.Thm_Formalism_L2_KerInert_SharpPolyP_sp_main
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP
open Formalism.L2.Ker Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.KerInert.SharpPolyP.Det
variable {ι : Type} [Fintype ι] {a : ℕ}
namespace Formalism.L2.KerInert.SharpPolyP
theorem _root_.solution : SharpPoly := by
  classical
  intro ι _ a Y fr hfr lam sS ν hν f hf
  obtain ⟨⟨Q0, k, hQ0⟩, heq⟩ := hf
  have hinv : ∀ y τ, (fr y τ).det ≠ 0 := fun y => (hfr (fr y)).1 ⟨y, rfl⟩
  have hwd : ∀ y y₂, fr y₂ = fr y → f y₂ = f y := by
    intro y y₂ h
    have hb : IsBor (fun _ : ι => (1 : Matrix (Fin a) (Fin a) ℂ)) := fun τ =>
      ⟨fun r s hsr => Matrix.one_apply_ne (ne_of_gt hsr), fun r => by simp⟩
    have := heq y y₂ (fun _ => 1) hb (fun τ => by rw [h, Matrix.mul_one])
    simpa using this
  let G : Y → ℂ := fun y => (∏ τ, (fr y τ).det ^ sS τ) * f y
  let Ft : (ι → Matrix (Fin a) (Fin a) ℂ) → ℂ := fun x => if h : ∃ y, fr y = x then G h.choose else 0
  have hFt : ∀ y, Ft (fr y) = G y := by
    intro y
    have h : ∃ y', fr y' = fr y := ⟨y, rfl⟩
    simp only [Ft, dif_pos h, G]
    rw [h.choose_spec, hwd y h.choose h.choose_spec]
  have hFt_wt : ∀ x β, (∀ τ, (x τ).det ≠ 0) → IsBor β →
      Ft (fun τ => x τ * β τ) = (∏ τ, ∏ r, β τ r r ^ ν τ r) * Ft x := by
    intro x β hx hβ
    obtain ⟨y, rfl⟩ := (hfr x).2 hx
    have hxb : ∀ τ, (fr y τ * β τ).det ≠ 0 := fun τ => by
      rw [Matrix.det_mul]; exact mul_ne_zero (hinv y τ) (sp_bor_det_ne hβ τ)
    obtain ⟨y₂, hy₂⟩ := (hfr (fun τ => fr y τ * β τ)).2 hxb
    rw [← hy₂, hFt, hFt]
    simp only [G]
    rw [heq y y₂ β hβ (fun τ => by rw [hy₂])]
    have hdet : ∀ τ, (fr y₂ τ).det = (fr y τ).det * ∏ r, β τ r r := fun τ => by
      rw [hy₂, Matrix.det_mul, sp_det_bor hβ]
    simp only [hdet, mul_zpow]
    have key : ∀ τ, (∏ r, β τ r r) ^ sS τ * ∏ r, β τ r r ^ lam τ r = ∏ r, β τ r r ^ ν τ r := by
      intro τ
      rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← zpow_add₀ ((hβ τ).2 r), add_comm, hν τ r, zpow_natCast]
    simp only [← key, Finset.prod_mul_distrib]
    ring
  have hP : ∀ x, (∀ τ, (x τ).det ≠ 0) →
      eval (pt x) (Q0 * ∏ τ, frDet ℂ a τ ^ (sS τ).toNat) = Ft x * ∏ τ, (x τ).det ^ (k τ + (-sS τ).toNat) := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hfr x).2 hx
    rw [hFt, map_mul, map_prod]
    simp only [map_pow, sp_eval_frDet, G]
    have hq' : eval (pt (fr y)) Q0 = f y * ∏ τ, (fr y τ).det ^ k τ := (hQ0 y).symm
    rw [hq']
    have key : ∀ τ, (fr y τ).det ^ k τ * (fr y τ).det ^ (sS τ).toNat =
        (fr y τ).det ^ sS τ * (fr y τ).det ^ (k τ + (-sS τ).toNat) := by
      intro τ
      have hd := hinv y τ
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hd, ← zpow_add₀ hd]
      congr 1
      have := Int.toNat_sub_toNat_neg (sS τ)
      push_cast
      omega
    calc f y * (∏ τ, (fr y τ).det ^ k τ) * ∏ τ, (fr y τ).det ^ (sS τ).toNat
        = f y * ∏ τ, ((fr y τ).det ^ k τ * (fr y τ).det ^ (sS τ).toNat) := by
          rw [Finset.prod_mul_distrib, mul_assoc]
      _ = f y * ∏ τ, ((fr y τ).det ^ sS τ * (fr y τ).det ^ (k τ + (-sS τ).toNat)) := by simp only [key]
      _ = _ := by rw [Finset.prod_mul_distrib]; ring
  obtain ⟨Q, hQ⟩ := sp_main ν Ft hFt_wt _ (fun τ => k τ + (-sS τ).toNat) _ rfl hP
  refine ⟨Q, ?_⟩
  funext y
  have := hQ (fr y) (hinv y)
  rw [hFt] at this
  exact this
end Formalism.L2.KerInert.SharpPolyP
