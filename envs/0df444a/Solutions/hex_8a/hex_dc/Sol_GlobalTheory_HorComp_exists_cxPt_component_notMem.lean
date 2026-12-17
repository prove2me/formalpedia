-- Prove2me | solution 1 for GlobalTheory.HorComp.exists_cxPt_component_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:12:59.054648+00:00
-- url     : https://prove2.me/submissions/ff454609-fb20-49a5-aeb4-19e2f43eb460

import Mathlib
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapCompSpMap
import Definitions.hex_d1.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFreeNeighbourhood
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_24.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexComponentAvoidsProperClosed
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_63.hex_05.Thm_GlobalTheory_IrrAn_ptsOf_nonempty
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
open GlobalTheory.HorComp
noncomputable section
open GlobalTheory GlobalTheory.HorComp
open CategoryTheory AlgebraicGeometry Limits
namespace GlobalTheory.HorComp
theorem _root_.solution {R : Type} [CommRing R] [IsDedekindDomain R] (f : R →+* ℂ)
    (hf : Function.Injective f) {Y : Scheme.{0}} [IsIntegral Y] (q : Y ⟶ Sp R) [LocallyOfFiniteType q]
    (C : Set (pullback q (spMap f) : Scheme.{0})) (hC : C ∈ irreducibleComponents (pullback q (spMap f) : Scheme.{0}))
    (T : Set Y) (hT : IsClosed T) (hη : genericPoint Y ∉ T) :
    ∃ y : CxPts q f, GlobalTheory.IrrAn.pt q f y (IsLocalRing.closedPoint ℂ) ∈ C ∧ y.1 (IsLocalRing.closedPoint ℂ) ∉ T := by
  have hfl : Flat (spMap f) := by
    rw [spMap, HasRingHomProperty.Spec_iff (P := @Flat)]
    letI := f.toAlgebra
    have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).2 hf
    have : Module.Flat R ℂ := inferInstance
    exact RingHom.flat_algebraMap_iff.2 this
  have hCc : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  have hξ : IsGenericPoint hC.1.genericPoint C := hC.1.isGenericPoint_genericPoint hCc
  obtain ⟨ξ', hξ', e⟩ := Flat.generalizingMap (pullback.fst q (spMap f))
    (genericPoint_specializes (pullback.fst q (spMap f) hC.1.genericPoint))
  have hξ'C : ξ' ∈ C := by
    have h : C ⊆ closure ({ξ'} : Set _) := by
      rw [← hξ.def]; exact specializes_iff_closure_subset.mp hξ'
    exact hC.2 isIrreducible_singleton.closure h (subset_closure rfl)
  have hO : IsOpen (pullback.fst q (spMap f) ⁻¹' Tᶜ) :=
    hT.isOpen_compl.preimage (pullback.fst q (spMap f)).continuous
  obtain ⟨y, hyC, hyT⟩ := GlobalTheory.IrrAn.ptsOf_nonempty R Y q f (C ∩ pullback.fst q (spMap f) ⁻¹' Tᶜ)
    (hCc.isLocallyClosed.inter hO.isLocallyClosed) ⟨ξ', hξ'C, by
      show pullback.fst q (spMap f) ξ' ∉ T
      rw [e]; exact hη⟩
  refine ⟨y, hyC, ?_⟩
  have e' : pullback.fst q (spMap f) (GlobalTheory.IrrAn.pt q f y (IsLocalRing.closedPoint ℂ)) =
      y.1 (IsLocalRing.closedPoint ℂ) :=
    congrArg (fun g : Sp ℂ ⟶ Y => g (IsLocalRing.closedPoint ℂ)) (pullback.lift_fst _ _ _)
  rw [← e']
  exact hyT
end GlobalTheory.HorComp
