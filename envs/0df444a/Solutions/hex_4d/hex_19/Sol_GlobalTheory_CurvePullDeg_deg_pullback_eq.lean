-- Prove2me | solution 1 for GlobalTheory.CurvePullDeg.deg_pullback_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:51.016368+00:00
-- url     : https://prove2.me/submissions/6ccbee6b-de54-40c5-91c4-cdf34a8c74ab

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_d3.hex_a9.Thm_GlobalTheory_ProjFin_interNumOn_eq_residueDegree_mul
import Theorems.hex_a4.hex_6e.Thm_GlobalTheory_SlopeEigen_degLB_det
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_fa.Thm_GlobalTheory_VB_IsVB_lbIso_det_pullback
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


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
theorem _root_.solution [IsAlgClosed k] (hC : IsSmoothProjCurve k C) (hC' : IsSmoothProjCurve k C')
    (π : C' ⟶ C) [IsFinite π] (hη : π (genericPoint C') = genericPoint C)
    (hf : ∀ a : k, π.appTop (algebraMap k Γ(C, ⊤) a) = algebraMap k Γ(C', ⊤) a)
    {E : C.Modules} {r : ℕ} (hE : IsVB E r) :
    deg k ((Scheme.Modules.pullback π).obj E) =
      (π.residueDegree (genericPoint C') : ℤ) * deg k E := by
  have hP := hC.toIsProjCurve
  have hP' := hC'.toIsProjCurve
  have hD := hE.isLB_det
  have hD' := (hE.pullback π).isLB_det
  have hDp := pull_isLB hD π
  have e₁ := ProjFin.interNumOn_eq_residueDegree_mul k C C' π hP.isProjOver hP.dim_eq hη _ hD
  rw [interNumOn_eq_interNum_pull hf (isLB_vecOne hD)] at e₁
  have e₂ : (fun j => ((![det E r] : Fin 1 → LB C) j).pull π) = ![(det E r).pull π] :=
    funext fun j => by fin_cases j; rfl
  rw [e₂] at e₁
  rw [← SlopeEigen.degLB_det hC' r (hE.pullback π), ← SlopeEigen.degLB_det hC r hE,
    ← degLB_congr hDp hD' (hE.lbIso_det_pullback π), hP'.degLB_eq_interNum hDp,
    hP.degLB_eq_interNum hD, e₁]
end GlobalTheory.CurvePullDeg
