-- Prove2me | solution 1 for GlobalTheory.LocM.Cht.trivOfAbSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:18:38.680821+00:00
-- url     : https://prove2.me/submissions/ad7ebfe9-dd08-4ace-aef9-b1bb88af9f87

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitMemRangeJKOfMemRangeJ
import Definitions.hex_6e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivOfAbSt
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_32.hex_c5.Thm_GlobalTheory_ArcNotAbelian_subsingleton_of_mem_abLocus
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht
namespace GlobalTheory.LocM.Cht
theorem _root_.solution : TrivOfAbSt := by
  intro E _ _ _ H Dw l Xo c O _ β Y p C P A _ hab
  have hloc : IsLocalHom A.f := ⟨fun a ha => by
    by_contra h
    exact (mem_maximalIdeal _).1 ((mem_maximalIdeal_ball (A.f a)).2 (A.f_loc a ((mem_maximalIdeal _).2 h))) ha⟩
  have e1 : spMap A.f (closedPoint _) = closedPoint A.R := comap_closedPoint A.f
  have e2 : P.yt (closedPoint ↥(intO ↥C.S)) = A.ι (closedPoint A.R) := by
    have h := congrArg (fun g : Sp ↥(intO ↥C.S) ⟶ Y.X => g (closedPoint ↥(intO ↥C.S))) A.fac
    exact h.symm.trans ((Scheme.Hom.comp_apply _ _ _).trans (congrArg A.ι e1))
  have h₁ : closedPoint A.R ∈ abLocus A.t.G :=
    (abLocus_pullback abLocusOne Y.t.semi A.m.cart.1 _).1 (e2 ▸ hab)
  have hmax : (maximalIdeal A.R ^ (0 + 1)).IsMaximal := by
    rw [zero_add, pow_one]; infer_instance
  have hF : IsField (A.R ⧸ maximalIdeal A.R ^ (0 + 1)) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 hmax
  have hle : maximalIdeal A.R ^ (0 + 1) ≤ (closedPoint A.R).asIdeal := by
    rw [zero_add, pow_one]; exact le_rfl
  obtain ⟨q, hq⟩ : closedPoint A.R ∈ Set.range (PrimeSpectrum.comap
      (Ideal.Quotient.mk (maximalIdeal A.R ^ (0 + 1)))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact hle
  let g := A.U.U.gt 0
  have m : Mono g.i := ⟨fun a b h => g.isKernel.hom_ext h (toUnit_unique _ _)⟩
  have hq' : thick A.R (maximalIdeal A.R) 0 q ∈ abLocus A.t.G := by
    rw [← hq] at h₁; exact h₁
  exact ArcNotAbelian.subsingleton_of_mem_abLocus A.t.G A.t.semi _ hF _ q hq' A.U.D.toPre.X g.i g.i_hom
end GlobalTheory.LocM.Cht
