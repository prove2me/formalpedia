-- Prove2me | solution 1 for GlobalTheory.KLFinite.kl_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:14:32.545221+00:00
-- url     : https://prove2.me/submissions/9c4018a7-0084-44aa-b50c-778b911684bd

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpav
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatKernelPolarisationCosetsOverDVR
import Definitions.hex_27.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGenThetaOfIsProjBy
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
import Definitions.hex_7a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KernelFiniteFlatHolds
import Definitions.hex_62.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleRationalPointsFiniteClosed
import Theorems.hex_8f.hex_12.Thm_GlobalTheory_KLFinite_finite_of_isFinite
import Theorems.hex_af.hex_bf.Thm_GlobalTheory_KLFinite_memKL_of_lam_eq_zero
import Theorems.hex_16.hex_cf.Thm_GlobalTheory_KLFinite_isClosed_point
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e7.hex_e2.Thm_GlobalTheory_kernelFiniteFlat_holds
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.KLFinite
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Over (Spec (CommRingCat.of K))) [GrpObj A], IsAbelianScheme A → ∀ (L : LB A.left) (hL : L.IsLB), Out.RelAmple A L → ∃ S : Finset A.left, (∀ s ∈ S, IsClosed ({s} : Set A.left)) ∧ ∀ x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A, GlobalTheory.CechPic.lam (cls L hL) (toUnit A ≫ x) (𝟙 A) = 0 → x.left (IsLocalRing.closedPoint K) ∈ S := by
  intro K _ _ A _ hA L hL ha
  obtain ⟨Z, i, -, hfin, -, hZ⟩ := GlobalTheory.kernelFiniteFlat_holds K A hA L hL ha
  have : Finite Z.left := GlobalTheory.KLFinite.finite_of_isFinite Z.hom
  have : IsProper A.hom := hA.proper
  have hr : (Set.range i.left).Finite := Set.finite_range _
  classical
  refine ⟨hr.toFinset.filter (fun s => IsClosed ({s} : Set A.left)), fun s hs => (Finset.mem_filter.1 hs).2,
    fun x hx => ?_⟩
  obtain ⟨z, hz⟩ := (hZ _ x).1 (GlobalTheory.KLFinite.memKL_of_lam_eq_zero hL x hx)
  refine Finset.mem_filter.2 ⟨hr.mem_toFinset.2 ⟨z.left (IsLocalRing.closedPoint K), ?_⟩,
    GlobalTheory.KLFinite.isClosed_point x⟩
  rw [← hz, Over.comp_left]
  rfl
end GlobalTheory.KLFinite
