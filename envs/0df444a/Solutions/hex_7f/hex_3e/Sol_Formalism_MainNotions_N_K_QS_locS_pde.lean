-- Prove2me | solution 1 for Formalism.MainNotions.N.K.QS.locS_pde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:49:22.43106+00:00
-- url     : https://prove2.me/submissions/572b9fe0-662f-47be-92ea-4b7c74216c48

import Definitions.hex_a6.hex_e2.Def_Formalism_AdmissibleDesigns_InertiaActsTrivially
import Definitions.hex_cc.hex_01.Def_Formalism_AdmissibleDesigns_CharacterTrivialWhereLattice
import Theorems.hex_f9.hex_40.Thm_Formalism_MainNotions_N_K_QS_r_act
import Theorems.hex_09.hex_43.Thm_Formalism_MainNotions_N_K_QS_chi_c_eq
import Theorems.hex_58.hex_c8.Thm_Formalism_MainNotions_N_K_QS_conj_eq
import Theorems.hex_78.hex_fc.Thm_Formalism_MainNotions_N_K_QS_conj_prod
import Theorems.hex_ff.hex_18.Thm_Formalism_MainNotions_N_K_QS_S_pde
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.QS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  [∀ k, IsScalarTower Dd.T' Dd.R' (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
namespace Formalism.MainNotions.N.K.QS
theorem _root_.solution (hE : Ev r π Dd) (hN : RepresentationBoundsCohomology.NormAt D.nd r ρ π) (hG5 : TruncatedSeriesCountingIdentities.admG5 i r) (h5x : TruncatedSeriesCountingIdentities.TameGeneratorConditions i)
    (c' : Fin D.R.t) (v : VS i) (hv : ¬ ∃ k, v.1 ∈ placesOver D.host.E (D.host.g k)) (g : GE D.nd)
    (hg : g ∈ IS i v) :
    ∃ a : Dd.R', a * ((Dd.r g - algebraMap Dd.T' Dd.R' ((Dd.χ g : Dd.T'ˣ) : Dd.T')) * Dd.E) = 0 ∧
      ∀ m : Mc i Dd c'.succ, a • m = 0 → m = 0 := by
  have hS := v.2
  have hcase := S_pde i hS hv
  have hA := (hG5 v.1 (Or.inl hS)).1 (by
    rcases hcase with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))
  have hu : IsUnit (D.nd.zeta i v.1 - 1) := (h5x v.1 (Or.inl hS)).2.2.2 hS hcase
  have hγ := D.nd.locNd_chebotarevPlace_mem i v.1
  refine ⟨Dd.r (D.nd.gam0 i v.1) - 1, ?_, ?_⟩
  · apply Subtype.ext
    funext x'
    simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one, ZeroMemClass.coe_zero,
      Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply]
    rw [Algebra.algebraMap_eq_smul_one, hE.smul_eval, hE.r_eval, hE.r_eval, hE.chi_eval]
    try simp only [OneMemClass.coe_one, Pi.one_apply]
    rw [← mul_assoc]
    refine (congrArg (· * _) ?_).trans (zero_mul _)
    obtain ⟨Pm, hPm⟩ := (hA (Dd.p x')).2
    have h1 := hPm _ hγ
    have h2 := hPm _ hg
    rw [Units.val_mul, Units.val_mul] at h1 h2
    have e1 := conj_eq Pm _ _ h1
    have e2 := conj_eq Pm _ _ h2
    have m1 : ((mapRep (algebraMap (D.nd.O i) (KK D.nd i)) (r (Dd.p x')) (D.nd.gam0 i v.1) : GL _ _) :
        Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) =
        (rO D.nd i r (Dd.p x') (D.nd.gam0 i v.1)).map (algebraMap (D.nd.O i) (FractionRing (D.nd.O i))) := rfl
    have m2 : ((mapRep (algebraMap (D.nd.O i) (KK D.nd i)) (r (Dd.p x')) g : GL _ _) :
        Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) =
        (rO D.nd i r (Dd.p x') g).map (algebraMap (D.nd.O i) (FractionRing (D.nd.O i))) := rfl
    rw [m1] at e1
    rw [m2] at e2
    rw [e1, e2, conj_prod]
    have hc1 : ((Pm⁻¹ : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) * (1 : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) * ((Pm : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) = 1 := by simp
    have hc2 : ∀ c : KK D.nd i, ((Pm⁻¹ : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) * (c • (1 : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i))) * ((Pm : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) =
        c • 1 := by intro c; simp
    rw [hc1, hc2]
    have hz : ∀ (d : Fin D.R.nV → KK D.nd i) (c : KK D.nd i),
        (Matrix.diagonal d - c • 1 : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) = Matrix.diagonal (fun k => d k - c) := by
      intro d c
      ext a b
      by_cases h : a = b <;> simp [h]
    have hz1 : ∀ (d : Fin D.R.nV → KK D.nd i),
        (Matrix.diagonal d - 1 : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) = Matrix.diagonal (fun k => d k - 1) := by
      intro d
      ext a b
      by_cases h : a = b <;> simp [h]
    rw [hz1, hz, Matrix.diagonal_mul_diagonal]
    have hd : ∀ f : Fin D.R.nV → KK D.nd i, f = 0 →
        ((Pm : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) * Matrix.diagonal f * ((Pm⁻¹ : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) = 0 := by
      intro f hf
      subst hf
      simp
    apply hd
    funext k
    simp only [Pi.zero_apply]
    split_ifs <;> simp [chi1]
  · intro m hm
    rw [sub_smul, r_act hE hN c', one_smul, chi_c_eq i h5x _ (Or.inl hS) c' _ hγ] at hm
    have h1 : (D.nd.zeta i v.1 - 1) • m = 0 := by
      rw [sub_smul, one_smul]
      exact hm
    obtain ⟨u, hu'⟩ := hu
    calc m = ((u⁻¹ : (D.nd.O i)ˣ) : D.nd.O i) • ((u : D.nd.O i) • m) := by
          rw [smul_smul, Units.inv_mul, one_smul]
      _ = 0 := by rw [hu', h1, smul_zero]
end Formalism.MainNotions.N.K.QS
