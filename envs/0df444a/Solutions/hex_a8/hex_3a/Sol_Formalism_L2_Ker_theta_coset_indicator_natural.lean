-- Prove2me | solution 1 for Formalism.L2.Ker.theta_coset_indicator_natural
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:14:16.022706+00:00
-- url     : https://prove2.me/submissions/7099c363-d38e-4fb1-9b70-7b6fddcb3dc1

import Mathlib
import Definitions.hex_b0.hex_10.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThind
import Definitions.hex_33.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MemHalfBOEquiv
import Definitions.hex_81.hex_ee.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MLConjTranspose
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Definitions.hex_79.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThindEq
import Theorems.hex_a2.hex_04.Thm_Formalism_L2_Ker_sumU_eq_inter
import Theorems.hex_33.hex_b9.Thm_Formalism_L2_Ker_exists_isLift
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_9f.hex_5d.Thm_Formalism_L2_Ker_KS_MM_fixedBy_map
import Theorems.hex_c6.hex_ad.Thm_Formalism_L2_Ker_KS_MM_inter_map
import Theorems.hex_a7.hex_96.Thm_Formalism_L2_Ker_KS_MM_mem_imgLat
import Theorems.hex_ea.hex_4b.Thm_Formalism_L2_Ker_KS_MM_opU_map
import Theorems.hex_27.hex_8d.Thm_Formalism_L2_Ker_KS_MM_relIdx_map
import Theorems.hex_e0.hex_b7.Thm_Formalism_L2_Ker_KS_MM_semiChar_map
import Theorems.hex_cf.hex_2d.Thm_Formalism_L2_Ker_TI_RV_embH
import Theorems.hex_b5.hex_92.Thm_Formalism_L2_Ker_TI_RV_symm_apply
import Theorems.hex_90.hex_a1.Thm_Formalism_L2_Ker_TI_alV_RV
import Theorems.hex_f9.hex_7b.Thm_Formalism_L2_Ker_TI_equiv_osmulW
import Theorems.hex_2a.hex_1f.Thm_Formalism_L2_Ker_TI_imgLat_laV
import Theorems.hex_36.hex_55.Thm_Formalism_L2_Ker_TI_isIsom_RV
import Theorems.hex_8a.hex_24.Thm_Formalism_L2_Ker_TI_isLift_conj
import Theorems.hex_24.hex_c8.Thm_Formalism_L2_Ker_TI_mem_halfAO_equiv
import Theorems.hex_68.hex_22.Thm_Formalism_L2_Ker_TI_mem_halfBO_equiv
import Theorems.hex_22.hex_5a.Thm_Formalism_L2_Ker_TI_mem_homAt_gmap
import Theorems.hex_72.hex_4d.Thm_Formalism_L2_Ker_TI_mem_perO_gmap
import Theorems.hex_a1.hex_32.Thm_Formalism_L2_Ker_heisHyp_of
import Theorems.hex_79.hex_55.Thm_Formalism_L2_Ker_isSdLat_gmap
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_Ker_repsOf_spec
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_fa.hex_8e.Thm_Formalism_L2_Th1_H_Tri_card_reps
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_62.hex_13.Thm_P2M_Formalism_L2_Ker_thInd_eq_lift__3372917eb2ee
import Theorems.hex_89.hex_93.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_mem_imgLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
namespace Formalism.L2.Ker
theorem _root_.solution : ThIndOfEq := by
  intro X A a b Sall D hst hD hLa hEq
  unfold Amb.ThIndEq
  intro γ γ' N N' c x hR z
  obtain ⟨hN, hN', hc, hcD, hx⟩ := hR
  obtain ⟨w, rfl⟩ := (TI.RV A γ γ').surjective z
  have hgN : IsSdLat (gmap γ.1 N) := isSdLat_gmap hN γ
  have hgN' : IsSdLat (gmap γ'.1 N') := isSdLat_gmap hN' γ'
  have hpull : ∀ v, A.pullV a b γ.1 γ'.1 ((TI.RV A γ γ') v) = v := fun v => by
    rw [← TI.RV_symm_apply, LinearEquiv.symm_apply_apply]

  have hx' : γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap ∈ divLat D (homAt Sall (gmap γ.1 N) (gmap γ'.1 N')) := by
    show ((D : 𝓞 X.E) • (LinearMap.id : HomE X.E a b →ₗ[𝓞 X.E] HomE X.E a b)) (TI.conjH γ.1 γ'.1 x) ∈ homAt Sall (gmap γ.1 N) (gmap γ'.1 N')
    rw [TI.mem_homAt_gmap, LinearMap.smul_apply, LinearMap.id_apply, TI.equiv_osmulW, LinearEquiv.symm_apply_apply]
    exact hx
  obtain ⟨s', hs'⟩ := exists_isLift A Sall (gmap γ.1 N) (gmap γ'.1 N') hLa hgN hgN' hD hcD hx'
  have hs : A.IsLift Sall N N' c x ((TI.conjH γ.1 γ'.1).symm s') := TI.isLift_conj A Sall γ.1 γ'.1 N N' c x s' hs'
  have hemb : embH (X.embC A.σ₀) A.δ s' = (TI.RV A γ γ') (embH (X.embC A.σ₀) A.δ ((TI.conjH γ.1 γ'.1).symm s')) := by
    rw [TI.RV_embH]
    congr 1
    exact ((TI.conjH γ.1 γ'.1).apply_symm_apply s').symm
  rw [thInd_eq_lift' A Sall (gmap γ.1 N) (gmap γ'.1 N') hLa hgN hgN' c hc _ s' hs' _,
    thInd_eq_lift' A Sall N N' hLa hN hN' c hc x _ hs _, hpull]

  have hL : LamC (X.embC A.σ₀) A.δ A.AA (gmap γ.1 N) (gmap γ'.1 N') = imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (LamC (X.embC A.σ₀) A.δ A.AA N N') :=
    (TI.imgLat_laV A γ γ' _ _ fun y => TI.mem_perO_gmap A.AA γ.1 γ'.1 N N' y).symm
  have hAc : AC (X.embC A.σ₀) A.δ A.AA Sall (gmap γ.1 N) (gmap γ'.1 N') c = imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (AC (X.embC A.σ₀) A.δ A.AA Sall N N' c) :=
    (TI.imgLat_laV A γ γ' _ _ fun y => TI.mem_halfAO_equiv (TI.conjH γ.1 γ'.1) (TI.mem_perO_gmap A.AA γ.1 γ'.1 N N') Sall c y).symm
  have hBc : BC (X.embC A.σ₀) A.δ A.AA Sall (gmap γ.1 N) (gmap γ'.1 N') c = imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (BC (X.embC A.σ₀) A.δ A.AA Sall N N' c) :=
    (TI.imgLat_laV A γ γ' _ _ fun y => TI.mem_halfBO_equiv (TI.conjH γ.1 γ'.1) (TI.mem_perO_gmap A.AA γ.1 γ'.1 N N') Sall c y).symm
  have hI : imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) ((LamC (X.embC A.σ₀) A.δ A.AA N N') ⊓ (AC (X.embC A.σ₀) A.δ A.AA Sall N N' c)) = imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (LamC (X.embC A.σ₀) A.δ A.AA N N') ⊓ imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (AC (X.embC A.σ₀) A.δ A.AA Sall N N' c) := by
    ext y
    rw [AddSubgroup.mem_inf, KS.MM.mem_imgLat, KS.MM.mem_imgLat, KS.MM.mem_imgLat, AddSubgroup.mem_inf]
  rw [hL, hAc, hBc]

  obtain ⟨hθ, hlev⟩ := (heisHyp_of A a b Sall hLa).2.2.2.2 N N' hN hN'
  obtain ⟨hSc, hr1, hr2, -⟩ := hlev c hc
  have hIso : IsIsom (HV A.sc) (HV A.sc) ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) := TI.isIsom_RV A hst γ γ'
  have hα : ∀ v, alV A.d A.sc ((TI.RV A γ γ') v) = alV A.d A.sc v := TI.alV_RV A hst γ γ'

  have hcard : (repsOf (imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (BC (X.embC A.σ₀) A.δ A.AA Sall N N' c)) (imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (LamC (X.embC A.σ₀) A.δ A.AA N N') ⊓ imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (AC (X.embC A.σ₀) A.δ A.AA Sall N N' c))).card =
      (repsOf (BC (X.embC A.σ₀) A.δ A.AA Sall N N' c) ((LamC (X.embC A.σ₀) A.δ A.AA N N') ⊓ (AC (X.embC A.σ₀) A.δ A.AA Sall N N' c))).card := by
    have hr1' : relIdx (imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (BC (X.embC A.σ₀) A.δ A.AA Sall N N' c)) (imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (LamC (X.embC A.σ₀) A.δ A.AA N N') ⊓ imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (AC (X.embC A.σ₀) A.δ A.AA Sall N N' c)) ≠ 0 := by
      rw [← hI, KS.MM.relIdx_map]; exact hr1
    rw [Formalism.L2.Th1.H.Tri.card_reps (repsOf_spec _ _ hr1'), Formalism.L2.Th1.H.Tri.card_reps (repsOf_spec _ _ hr1), ← hI]
    exact KS.MM.relIdx_map _ _ _

  have he : ∀ v, A.e a b (gmap γ.1 N) (gmap γ'.1 N') ((TI.RV A γ γ') v) = A.e a b N N' v := fun v => by
    rw [hEq γ γ' N N' hN hN' ((TI.RV A γ γ') v), hpull]
  have hsum : ∀ v, sumU (HV A.sc) (alV A.d A.sc) (repsOf (imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (LamC (X.embC A.σ₀) A.δ A.AA N N')) (imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (BC (X.embC A.σ₀) A.δ A.AA Sall N N' c))) (A.e a b (gmap γ.1 N) (gmap γ'.1 N')) ((TI.RV A γ γ') v) =
      sumU (HV A.sc) (alV A.d A.sc) (repsOf (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA Sall N N' c)) (A.e a b N N') v := by
    intro v
    have hr2' : relIdx (imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (LamC (X.embC A.σ₀) A.δ A.AA N N')) (imgLat ((TI.RV A γ γ' : VCx X.Tau a b ≃ₗ[ℂ] VCx X.Tau a b) : VCx X.Tau a b →ₗ[ℂ] VCx X.Tau a b) (BC (X.embC A.σ₀) A.δ A.AA Sall N N' c)) ≠ 0 := by
      rw [KS.MM.relIdx_map]; exact hr2
    have hSB' := KS.MM.semiChar_map (HV A.sc) (HV A.sc) (TI.RV A γ γ') hIso (BC (X.embC A.σ₀) A.δ A.AA Sall N N' c) (alV A.d A.sc) (alV A.d A.sc) hα hSc.2.2.1
    have hfix' := KS.MM.fixedBy_map (HV A.sc) (HV A.sc) (TI.RV A γ γ') hIso (LamC (X.embC A.σ₀) A.δ A.AA N N') (alV A.d A.sc) (alV A.d A.sc) hα
      (A.e a b N N') (A.e a b (gmap γ.1 N) (gmap γ'.1 N')) he hθ
    rw [sumU_eq_inter hSc.1 hSB' hfix' (repsOf_spec _ _ hr2') hr2' ((TI.RV A γ γ') v), sumU_eq_inter hSc.1 hSc.2.2.1 hθ (repsOf_spec _ _ hr2) hr2 v,
      KS.MM.inter_map (HV A.sc) (HV A.sc) hSc.1 hSc.1 (TI.RV A γ γ') hIso (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA Sall N N' c) (alV A.d A.sc) (alV A.d A.sc) hα hSc.2.2.1 hr2
        (A.e a b N N') (A.e a b (gmap γ.1 N) (gmap γ'.1 N')) he hθ v, KS.MM.relIdx_map]
  rw [hcard, hemb, hα, ← map_neg (TI.RV A γ γ'),
    KS.MM.opU_map (HV A.sc) (HV A.sc) (TI.RV A γ γ') hIso _ _ hsum]
end Formalism.L2.Ker
