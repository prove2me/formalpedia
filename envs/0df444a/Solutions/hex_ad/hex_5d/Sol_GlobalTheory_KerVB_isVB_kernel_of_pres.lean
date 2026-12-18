-- Prove2me | solution 1 for GlobalTheory.KerVB.isVB_kernel_of_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:33:38.760657+00:00
-- url     : https://prove2.me/submissions/4eb537f1-0296-4ed4-b63d-149aa6079f4f

import Mathlib
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_0e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelVectorBundleOfPresentation
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_AdicColimit_IsAdicColimit_of_iso
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_ChainPts_IsExtA_of_iso
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_24.hex_fd.Thm_GlobalTheory_FrobFilt_ExtPres_isVB_kernel
import Theorems.hex_7c.hex_9d.Thm_GlobalTheory_FrobFilt_ExtPres_kernel_step
import Theorems.hex_31.hex_f2.Thm_GlobalTheory_FrobFilt_NoEmb_of_iso
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_69.hex_06.Thm_P2M_GlobalTheory_FrobFilt_ExtPres_mono___114696737d8f
import Theorems.hex_1e.hex_0b.Thm_P2M_GlobalTheory_HodgeTateImage_lift___a6b2a1cebbed
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
open GlobalTheory.FrobFilt.ExtPres
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerVB
namespace GlobalTheory.KerVB
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B : GlobalTheory.Vert.Model O) (P₁ P₃ : Pres B) (r : ℕ) (F : B.X.Modules) (j : F ⟶ P₁.mod), GlobalTheory.VB.IsVB F r → Nonempty (cokernel j ≅ P₃.mod) → GlobalTheory.VB.IsVB (kernel j) r := by
  intro O _ _ _ B P₁ P₃ r F j hF ⟨e₃⟩
  have := mono_ψ P₁
  let q : P₁.E ⟶ P₁.mod := cokernel.π P₁.ψ
  haveI : Epi q := inferInstanceAs (Epi (cokernel.π P₁.ψ))
  let c : P₁.mod ⟶ cokernel j := cokernel.π j
  let g : P₁.E ⟶ cokernel j := q ≫ c
  haveI : Epi g := epi_comp q c
  obtain ⟨hK, -⟩ := kernel_step P₃ e₃ g P₁.vb
  have hψq : P₁.ψ ≫ q = 0 := cokernel.condition P₁.ψ
  let ψ' : P₁.E' ⟶ kernel g := kernel.lift g P₁.ψ (by
    change P₁.ψ ≫ q ≫ c = 0
    rw [← Category.assoc, hψq, zero_comp])
  have hψ' : ψ' ≫ kernel.ι g = P₁.ψ := kernel.lift_ι _ _ _
  haveI : Mono ψ' := by
    have : Mono (ψ' ≫ kernel.ι g) := by rw [hψ']; infer_instance
    exact mono_of_mono ψ' (kernel.ι g)
  have hkc : (kernel.ι g ≫ q) ≫ c = 0 := by
    rw [Category.assoc]; exact kernel.condition g
  let k' : kernel g ⟶ Abelian.image j := kernel.lift (cokernel.π j) (kernel.ι g ≫ q) hkc
  have hk' : k' ≫ Abelian.image.ι j = kernel.ι g ≫ q := kernel.lift_ι _ _ _
  have h0 : ψ' ≫ k' = 0 := by
    rw [← cancel_mono (Abelian.image.ι j), Category.assoc, hk', ← Category.assoc, hψ', hψq, zero_comp]
  have hC : (ShortComplex.mk P₁.ψ q hψq).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel P₁.ψ)
  let T : ShortComplex B.X.Modules := ShortComplex.mk ψ' k' h0
  have hT : T.Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    have hx' : x ≫ k' = 0 := hx
    have hxq : (x ≫ kernel.ι g) ≫ q = 0 := by
      rw [Category.assoc, ← hk', ← Category.assoc, hx', zero_comp]
    obtain ⟨A', π', hπ', x₁, hx₁⟩ := hC.exact_up_to_refinements _ hxq
    refine ⟨A', π', hπ', x₁, ?_⟩
    change π' ≫ x = x₁ ≫ ψ'
    rw [← cancel_mono (kernel.ι g), Category.assoc, Category.assoc, hψ']
    exact hx₁
  haveI hk'e : Epi k' := by
    rw [epi_iff_surjective_up_to_refinements]
    intro A y
    obtain ⟨A', π', hπ', x, hx⟩ := surjective_up_to_refinements_of_epi q (y ≫ Abelian.image.ι j)
    have hxg : x ≫ g = 0 := by
      change x ≫ q ≫ c = 0
      rw [← Category.assoc, ← hx, Category.assoc, Category.assoc]
      rw [show Abelian.image.ι j ≫ c = 0 from kernel.condition _, comp_zero, comp_zero]
    refine ⟨A', π', hπ', kernel.lift g x hxg, ?_⟩
    rw [← cancel_mono (Abelian.image.ι j), Category.assoc, Category.assoc, hk', kernel.lift_ι_assoc, hx]
  haveI : Epi T.g := hk'e
  let eI : cokernel ψ' ≅ Abelian.image j :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hT.gIsCokernel
  let f : F ⟶ cokernel ψ' := Abelian.factorThruImage j ≫ eI.inv
  haveI : Epi f := epi_comp _ _
  have h1 : GlobalTheory.VB.IsVB (kernel f) r := isVB_kernel ψ' f hF hK P₁.vb'
  have e1 : kernel f ≅ kernel (Abelian.factorThruImage j) := kernelCompMono _ _
  have e2 : kernel (Abelian.factorThruImage j ≫ Abelian.image.ι j) ≅ kernel (Abelian.factorThruImage j) :=
    kernelCompMono _ _
  have e3 : kernel j ≅ kernel (Abelian.factorThruImage j) :=
    (kernelIsoOfEq (Abelian.image.fac j).symm) ≪≫ e2
  exact h1.of_iso (e1 ≪≫ e3.symm)
end GlobalTheory.KerVB
