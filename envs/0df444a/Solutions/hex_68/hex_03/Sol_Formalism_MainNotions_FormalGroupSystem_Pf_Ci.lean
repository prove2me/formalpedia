-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Ci
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:05:13.771166+00:00
-- url     : https://prove2.me/submissions/e9db42d5-e3a3-4916-ad7f-4185f2055e3b

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
import Theorems.hex_ab.hex_1d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Ar_eq
import Theorems.hex_df.hex_84.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmR_coe
import Theorems.hex_6f.hex_ad.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_KkR_coe
import Theorems.hex_44.hex_2b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Kc_coe
import Theorems.hex_0b.hex_54.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_zpow_nu
import Theorems.hex_c6.hex_3e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_beFam_eq
import Theorems.hex_64.hex_12.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_uExt_eq
import Theorems.hex_d7.hex_6b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Zop_coe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e7.hex_90.Thm_Formalism_InvariantFactorPaths_G7_theorem_c_i
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_00.hex_f6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yv_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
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


section
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
section Num
variable {n' k1 : ℕ}
end Num
section Main
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
end Main
section Main2
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
private theorem eval_smul_esymm_eq_pow_mul {K σ : Type} [Field K] [Fintype σ] (c : K) (x : σ → K) (l : ℕ) :
    MvPolynomial.eval (fun s => c * x s) (MvPolynomial.esymm σ K l) =
      c ^ l * MvPolynomial.eval x (MvPolynomial.esymm σ K l) := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
end Main2
section Assemble
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
end Assemble
end Formalism.MainNotions.FormalGroupSystem.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hT : RestTmFQ X) (h3b : ∀ j < X.mm, ∀ F ∈ X.FQ j, X.Kz j F ∈ X.FQ (j + 1)) (v : X.Pl)
    (u m : ℕ → X.G.Kf) (hu : ∀ l ∈ Icc 1 X.mm, u l ≠ 0)
    (H : ∀ j < X.mm, ∀ i : ℕ, ∀ F ∈ X.FQ j, X.ecal v i (j + 1) (X.Kz j F) =
      (u (j + 1) ^ i) • X.Kz j (∑ l ∈ range (i + 1),
        (MvPolynomial.eval (fun x : Fin (X.t + 1) => m (j + 1) * X.qh v x.val)
          (MvPolynomial.esymm (Fin (X.t + 1)) X.G.Kf l)) • X.ecal v (i - l) j F)) :
    ∀ j < X.mm, ∀ F ∈ X.FQ 0, X.Zop v u (mHat u m) (j + 1) (X.chainK (j + 1) F) =
      ((p : X.G.Kf) ^ (PrZ X.t X.G.P.r (X.G.P.lam0 v) (X.w v) (j + 1))) • X.chainK (j + 1) (X.yv v F) := by
  intro j hj F hF
  have hj1 : j + 1 ≤ X.mm := by omega
  have hr : X.G.P.r ≤ X.G.P.m + 1 := by
    have := (X.std v).two_r
    omega
  have he : ∀ (a i : ℕ) (c : X.G.Kf) (F : X.Fm a),
      (((p : X.G.Kf) ^ (X.G.P.n' v / 2)) ^ (-((i : ℤ) * ((Formalism.InvariantFactorPaths.G7.NN (X.G.P.m + 1) X.t a : ℤ) - i)))) •
        (c • X.Tm v i a F) = c • X.ecal v i a F := by
    intro a i c F
    rw [smul_comm, Sys.ecal, zpow_nu]
    congr 3
    simp only [Formalism.InvariantFactorPaths.G7.NN, Formalism.MainNotions.FormalGroupSystem.NN]
    push_cast
    ring
  have hp : (p : X.G.Kf) ≠ 0 := by
    have hs := X.G.P.setting v
    haveI := hs.frac_alt
    intro h0
    apply hs.p_unif.ne_zero
    apply IsFractionRing.injective (X.G.P.W v) (X.G.P.Qq v)
    apply (X.G.P.ι v).injective
    rw [map_natCast, map_natCast, map_zero, map_zero]
    exact h0
  have key := Formalism.InvariantFactorPaths.G7.theorem_c_i X.G.Kf (Fin (X.G.P.n' v)) (fun j => X.FQ j) (KkR X h3b)
    (fun a i => ((∏ b ∈ Icc 1 a, uExt X u b) ^ i)⁻¹ • TmR X hT v a i) (p : X.G.Kf) (X.G.P.n' v / 2)
    (X.G.P.m + 1) X.t X.G.P.r (j + 1) (univ.filter fun s : Fin (X.G.P.n' v) => ¬ IsOddPos s)
    (univ.filter fun s : Fin (X.G.P.n' v) => IsOddPos s) (fun s a => lamI (X.G.P.lam0 v) s a) (X.w v)
    (fun l => (∏ a ∈ Icc 1 (l - 1), uExt X u a)⁻¹ * m l) hp hr ?hI
  case hI =>
    unfold Formalism.InvariantFactorPaths.G7.Intertwine
    intro j' hj' i
    have hj'm : j' < X.mm := by omega
    have hF' : ∀ l, Formalism.InvariantFactorPaths.G7.eF (fun x : Fin (X.t + 1) => (∏ a ∈ Icc 1 (j' + 1 - 1), uExt X u a)⁻¹ *
        m (j' + 1) * Formalism.InvariantFactorPaths.G7.beFam ((p : X.G.Kf) ^ (X.G.P.n' v / 2)) (X.t + 1) x) l =
        ((∏ a ∈ Icc 1 j', uExt X u a)⁻¹) ^ l * MvPolynomial.eval (fun x : Fin (X.t + 1) => m (j' + 1) * X.qh v x.val)
          (MvPolynomial.esymm (Fin (X.t + 1)) X.G.Kf l) := by
      intro l
      simp only [Formalism.InvariantFactorPaths.G7.eF, beFam_eq, Nat.add_sub_cancel, mul_assoc]
      exact eval_smul_esymm_eq_pow_mul _ _ l
    apply LinearMap.ext
    intro G
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul,
      AddSubmonoidClass.coe_finset_sum, TmR_coe, KkR_coe X h3b hj'm]
    simp only [he]
    rw [H j' hj'm i _ G.2, smul_smul, ← map_smul (X.Kz j'), Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [smul_smul, smul_smul]
    congr 1
    rw [hF' l, Finset.prod_Icc_succ_top (by omega : 1 ≤ j' + 1), uExt_eq X u (by rw [Finset.mem_Icc]; omega)]
    have hu' : u (j' + 1) ≠ 0 := hu _ (by rw [Finset.mem_Icc]; omega)
    have hl' : l ≤ i := by
      rw [Finset.mem_range] at hl
      omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl'
    have hu'' : u (j' + 1) ^ (l + d) ≠ 0 := pow_ne_zero _ hu'
    rw [Nat.add_sub_cancel_left, mul_pow, mul_inv, mul_assoc ((∏ a ∈ Icc 1 j', uExt X u a) ^ (l + d))⁻¹,
      inv_mul_cancel₀ hu'', mul_one, pow_add, mul_inv, inv_pow]
    ring
  have k2 := congrArg Subtype.val (LinearMap.congr_fun key ⟨F, hF⟩)
  have h0 : (∏ b ∈ Icc 1 0, uExt X u b) = 1 := by simp
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.coe_smul, Zop_coe X hT v u m hj1,
    Kc_coe X h3b (j + 1) hj1, TmR_coe, h0, one_pow, inv_one, one_smul, map_smul] at k2
  rw [← Ar_eq (X.G.P.lam0 v) X.G.P.r hr] at k2
  rw [yv_eq X v F, map_smul]
  exact k2
end Formalism.MainNotions.FormalGroupSystem.Pf
