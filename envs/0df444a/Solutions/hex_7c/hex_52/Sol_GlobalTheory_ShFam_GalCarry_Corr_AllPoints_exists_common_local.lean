-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.Corr.AllPoints.exists_common_local
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:23:20.082657+00:00
-- url     : https://prove2.me/submissions/0e758624-2aa8-4a87-9f2d-913b0fa3ef62

import Mathlib
import Definitions.hex_53.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_ff.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointRelationOfMorphism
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
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr GlobalTheory.ShFam.GalCarry.Corr.AllPoints
theorem _root_.solution {A W K : Type} [CommRing A] [IsLocalRing A] [CommRing W] [IsLocalRing W] [Field K]
    (ψ : A →+* W) [IsLocalHom ψ] (χ : A →+* K) [IsLocalHom χ] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (r : W →+* Ω) (β : K →+* Ω),
      RingHom.ker r = IsLocalRing.maximalIdeal W ∧ r.comp ψ = β.comp χ := by
  obtain ⟨Ω, hΩ, hcl, a, b, hab⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
      (a : IsLocalRing.ResidueField W →+* Ω) (b : K →+* Ω),
      a.comp (IsLocalRing.ResidueField.map ψ) = b.comp (IsLocalRing.ResidueField.lift χ) := by
    letI := (IsLocalRing.ResidueField.map ψ).toAlgebra
    letI := (IsLocalRing.ResidueField.lift χ).toAlgebra
    haveI : Nontrivial (TensorProduct (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField W) K) :=
      Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ _ _
        (IsLocalRing.ResidueField.map ψ).injective (IsLocalRing.ResidueField.lift χ).injective
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField W) K)
    letI := Ideal.Quotient.field M
    refine ⟨AlgebraicClosure (TensorProduct (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField W) K ⧸ M),
      inferInstance, inferInstance,
      (algebraMap _ _).comp ((Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom),
      (algebraMap _ _).comp ((Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom), ?_⟩
    have key : ∀ x, (TensorProduct.tmul (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField.map ψ x) (1:K) :
        TensorProduct (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField W) K) =
        TensorProduct.tmul (IsLocalRing.ResidueField A) (1 : IsLocalRing.ResidueField W) (IsLocalRing.ResidueField.lift χ x) := by
      intro x
      change TensorProduct.tmul (IsLocalRing.ResidueField A) (algebraMap _ (IsLocalRing.ResidueField W) x) (1:K) =
        TensorProduct.tmul (IsLocalRing.ResidueField A) (1 : IsLocalRing.ResidueField W) (algebraMap _ K x)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    ext x
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.includeRight_apply, key]
  refine ⟨Ω, hΩ, hcl, a.comp (IsLocalRing.residue W), b, ?_, ?_⟩
  · ext x
    simp [RingHom.mem_ker, IsLocalRing.residue_eq_zero_iff]
  · ext x
    simpa using RingHom.congr_fun hab (IsLocalRing.residue A x)
