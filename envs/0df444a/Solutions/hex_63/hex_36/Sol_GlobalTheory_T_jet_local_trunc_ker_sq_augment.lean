-- Prove2me | solution 1 for GlobalTheory.T.jet_local_trunc_ker_sq_augment
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:08:21.279526+00:00
-- url     : https://prove2.me/submissions/1b1972ef-fd18-4b8e-8c87-15ba92cdeae0

import Mathlib
import Definitions.hex_c8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetLocalTruncKerSqAugment
import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_b2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetLocalTruncKerSqAugmentStatement
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem solution : ∀ {S : Type} [Field S] {ρ : Type} (m : ℕ),
    IsLocalRing (Jet S ρ m) ∧ RingHom.ker (jetTrunc : Jet S ρ (m + 1) →ₐ[S] Jet S ρ m) ^ 2 = ⊥ ∧
    (Algebra.ofId S (Jet S ρ 0)).comp (jetAug : Jet S ρ 0 →ₐ[S] S) = AlgHom.id S (Jet S ρ 0) := by
  intro S _ ρ m
  have hnil : ∀ (k : ℕ) (P : MvPolynomial ρ S), P ∈ Formalism.L2.Pj.orig S ρ →
      IsNilpotent (Ideal.Quotient.mk (Formalism.L2.Pj.orig S ρ ^ (k + 1)) P) := by
    intro k P hP
    refine ⟨k + 1, ?_⟩
    rw [← _root_.map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hP (k + 1)
  refine ⟨?_, ?_, ?_⟩
  · have hnt : Nontrivial (Formalism.L2.Pj.Jet S ρ m) := by
      refine ⟨⟨1, 0, fun h => ?_⟩⟩
      have h' := congrArg (Formalism.L2.Pj.jetAug : Formalism.L2.Pj.Jet S ρ m →ₐ[S] S) h
      rw [_root_.map_one, _root_.map_zero] at h'
      exact _root_.one_ne_zero h'
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_
    intro a
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hsub := Formalism.L2.Pj.sub_const_mem_orig P
    by_cases hc : MvPolynomial.constantCoeff P = 0
    · right
      rw [hc, _root_.map_zero, _root_.sub_zero] at hsub
      exact (hnil m P hsub).isUnit_one_sub
    · left
      have hdec : Ideal.Quotient.mk (Formalism.L2.Pj.orig S ρ ^ (m + 1)) P =
          Ideal.Quotient.mk (Formalism.L2.Pj.orig S ρ ^ (m + 1))
            (MvPolynomial.C (MvPolynomial.constantCoeff P)) +
          Ideal.Quotient.mk (Formalism.L2.Pj.orig S ρ ^ (m + 1))
            (P - MvPolynomial.C (MvPolynomial.constantCoeff P)) := by
        rw [← _root_.map_add]
        congr 1
        ring
      rw [hdec]
      refine (hnil m _ hsub).isUnit_add_left_of_commute ?_ (Commute.all _ _)
      have hu : IsUnit (MvPolynomial.C (MvPolynomial.constantCoeff P) : MvPolynomial ρ S) :=
        (Ne.isUnit hc).map MvPolynomial.C
      exact hu.map (Ideal.Quotient.mk (Formalism.L2.Pj.orig S ρ ^ (m + 1)))
  · rw [_root_.pow_two, _root_.eq_bot_iff]
    refine Ideal.mul_le.mpr ?_
    intro x hx y hy
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [RingHom.mem_ker] at hx hy
    have hx' : Ideal.Quotient.mk (Formalism.L2.Pj.orig S ρ ^ (m + 1)) P = 0 := hx
    have hy' : Ideal.Quotient.mk (Formalism.L2.Pj.orig S ρ ^ (m + 1)) Q = 0 := hy
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx' hy'
    rw [← _root_.map_mul, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    have hPQ : P * Q ∈ Formalism.L2.Pj.orig S ρ ^ (m + 1) * Formalism.L2.Pj.orig S ρ ^ (m + 1) :=
      Ideal.mul_mem_mul hx' hy'
    rw [← _root_.pow_add] at hPQ
    exact Ideal.pow_le_pow_right (by omega) hPQ
  · apply AlgHom.ext
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hsub := Formalism.L2.Pj.sub_const_mem_orig P
    have h1 : (Formalism.L2.Pj.jetAug : Formalism.L2.Pj.Jet S ρ 0 →ₐ[S] S)
        (Ideal.Quotient.mk (Formalism.L2.Pj.orig S ρ ^ (0 + 1)) P) =
        MvPolynomial.aeval (fun _ => (0 : S)) P := rfl
    have h2 : algebraMap S (Formalism.L2.Pj.Jet S ρ 0) (MvPolynomial.constantCoeff P) =
        Ideal.Quotient.mk (Formalism.L2.Pj.orig S ρ ^ (0 + 1))
          (MvPolynomial.C (MvPolynomial.constantCoeff P)) := rfl
    have h3 : MvPolynomial.aeval (fun _ => (0 : S)) P = MvPolynomial.constantCoeff P := by
      rw [MvPolynomial.aeval_zero']
      rfl
    show algebraMap S (Formalism.L2.Pj.Jet S ρ 0)
        ((Formalism.L2.Pj.jetAug : Formalism.L2.Pj.Jet S ρ 0 →ₐ[S] S)
          (Ideal.Quotient.mk (Formalism.L2.Pj.orig S ρ ^ (0 + 1)) P)) =
        Ideal.Quotient.mk (Formalism.L2.Pj.orig S ρ ^ (0 + 1)) P
    rw [h1, h3, h2, Ideal.Quotient.eq]
    have hpow : Formalism.L2.Pj.orig S ρ ^ (0 + 1) = Formalism.L2.Pj.orig S ρ := by
      rw [Nat.zero_add, _root_.pow_one]
    rw [hpow]
    have hneg := Submodule.neg_mem _ hsub
    rwa [_root_.neg_sub] at hneg
