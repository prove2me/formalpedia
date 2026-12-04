-- Prove2me | solution 1 for GlobalTheory.GeneratorFrame.exists_spanning
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:29:54.553775+00:00
-- url     : https://prove2.me/submissions/2922c822-ae1d-4c6b-bf15-f75b81a43015

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Definitions.hex_45.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsUnitOfGenerates
import Definitions.hex_23.hex_09.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFie
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_4a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaFrameExpansionFramedPointGenerator
import Theorems.hex_d6.hex_97.Thm_GlobalTheory_GeneratorFrame_spans_toPow
import Theorems.hex_ae.hex_59.Thm_GlobalTheory_GeneratorFrame_gs_isoMaps
import Theorems.hex_d2.hex_d1.Thm_P2M_GlobalTheory_GeneratorFrame_gs_appLE__126f9094b09f
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.GeneratorFrame
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.GeneratorFrame
theorem _root_.solution {R : Type} [CommRing R] (p : X ⟶ Sp R) {L L' : LB X} (e : L = L') (θ : LB.Sec L)
    (h : ∀ σ : LB.Sec L, ∃ a : R, ∀ i, σ.f i = resG X le_top (p.appTop.hom (toΓ R a)) * θ.f i)
    {M : LB Y} (f : Y ⟶ X) (w : LB.Iso M (L.pull f)) (σ : LB.Sec M) (θ₂ : LB.Sec (L.pull f))
    (hm : IsoMaps w σ θ₂) (hp : PullSec f θ θ₂) :
    ∃ ϑ : H0 L' 1, (∀ s : H0 L' 1, ∃ b : R, SecIsMul p b s ϑ) ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J : (Z ⟶ X) → L'.ι) (j' : M.ι), Good L' z J → r z ∈ M.U j' →
        sval ϑ (r ≫ f) z J = (gv (isoCast e f w) r z (fun _ => J (r ≫ f)) j').val * gs r z (M.U j') (σ.f j') := by
  subst e
  refine ⟨toPow θ, spans_toPow p θ h, fun Z r z J j' hJ hj' => ?_⟩
  have h₁ : r z ∈ (L.pull f).U (fun _ => J (r ≫ f)) := mem_pull.2 (hJ (r ≫ f))
  have le : (L.pull f).U (fun _ => J (r ≫ f)) ≤ f ⁻¹ᵁ L.U (J (r ≫ f)) := fun _ hy => mem_pull.1 hy
  refine Eq.trans ?_ (gs_isoMaps hm r z _ j' h₁ hj')
  rw [sval_of _ (r ≫ f) z J (fun _ => J (r ≫ f)) (fun _ => by rw [Category.comp_id]), hp _ le, gs_appLE' r f z _ _ le h₁]
  exact gs_res (r ≫ f) z _ (le_wchart L _ (hJ (r ≫ f))) _
end GlobalTheory.GeneratorFrame
