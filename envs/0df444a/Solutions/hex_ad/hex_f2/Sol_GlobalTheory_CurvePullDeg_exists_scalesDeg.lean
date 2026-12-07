-- Prove2me | solution 1 for GlobalTheory.CurvePullDeg.exists_scalesDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:25:38.860239+00:00
-- url     : https://prove2.me/submissions/d4705980-346a-45b1-954d-5b6d507286dd

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_1a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeAndEigenDegrees
import Definitions.hex_54.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforward
import Definitions.hex_10.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPointResidueNonzero
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldMapFiniteOfQuasiFinite
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_b3.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleOfDensePart
import Definitions.hex_12.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfSurjective
import Theorems.hex_40.hex_3f.Thm_GlobalTheory_CurvePullDeg_map_genericPoint
import Theorems.hex_b4.hex_70.Thm_GlobalTheory_CurvePullDeg_flat_of_surjective
import Theorems.hex_4d.hex_19.Thm_GlobalTheory_CurvePullDeg_deg_pullback_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_93.hex_57.Thm_GlobalTheory_PullbackFinitePoint_residueDegree_ne_zero_iff_finite
import Theorems.hex_d4.hex_21.Thm_GlobalTheory_QCoh_mono_pullback_map
import Theorems.hex_17.hex_2f.Thm_GlobalTheory_SlopeEigen_isVB_of_mono
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_2b.hex_f9.Thm_GlobalTheory_residueFieldMap_finite_of_locallyQuasiFinite
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
open GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurvePullDeg
variable {k : Type} [Field k] {C C' : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]
  [Algebra k Γ(C', ⊤)] [IsIntegral C']
namespace GlobalTheory.CurvePullDeg
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (C C' : Scheme.{0})
    [Algebra k Γ(C, ⊤)] [IsIntegral C] [Algebra k Γ(C', ⊤)] [IsIntegral C'],
    IsSmoothProjCurve k C → IsSmoothProjCurve k C' → ∀ π : C' ⟶ C, IsCover k π →
      ∃ m : ℕ, 0 < m ∧ GlobalTheory.IndefiniteRowSideFullHecke.FiniteDegreeMorphisms.ScalesDeg k π m := by
  intro k _ _ C C' _ _ _ _ hC hC' π hπ
  obtain ⟨hfin, hsurj, hcomp⟩ := hπ
  haveI := hfin
  haveI := hsurj
  haveI : Flat π := flat_of_surjective hC π
  have hη := map_genericPoint π
  have hf : ∀ a : k, π.appTop (algebraMap k Γ(C, ⊤) a) = algebraMap k Γ(C', ⊤) a := fun a => by
    rw [algebraMap_eq_strHom k C a, algebraMap_eq_strHom k C' a, ← hcomp, Scheme.Hom.comp_appTop]
    rfl
  have hdeg : 0 < π.residueDegree (genericPoint C') := Nat.pos_of_ne_zero
    ((PullbackFinitePoint.residueDegree_ne_zero_iff_finite π _).2
      (residueFieldMap_finite_of_locallyQuasiFinite π _))
  refine ⟨_, hdeg, fun E r hE => ⟨deg_pullback_eq hC hC' π hη hf hE, fun G i hi => ?_⟩⟩
  haveI := hi.mono
  haveI := hi.isFiniteQC
  have hG := SlopeEigen.isVB_of_mono hC hE i
  haveI := hG.isQuasicoherent
  haveI := hE.isQuasicoherent
  exact ⟨⟨QCoh.mono_pullback_map π i, (hG.pullback π).isFiniteQC⟩, deg_pullback_eq hC hC' π hη hf hG⟩
end GlobalTheory.CurvePullDeg
