-- Prove2me | solution 1 for GlobalTheory.Mum.has_of_galAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:48:30.965849+00:00
-- url     : https://prove2.me/submissions/b3923aa0-3949-4ed4-ac1f-da180b6d7d60

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_5c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedGenericFibreDescendsGaloisStatement
import Definitions.hex_38.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBundleDescendsAlongGaloisExtensionStatement
import Definitions.hex_42.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationCompleteLocalEvenOnTorusStatement
import Definitions.hex_08.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationPullbackInjectiveLocStatement
import Definitions.hex_da.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoGenericFibreDescendFiniteExtStatement
import Definitions.hex_a5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenCubicalTrivialisationDescendedClosedTorusStatement
import Definitions.hex_d6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyDegDataIsoOfGaloisDescendedGroupStatement
import Definitions.hex_16.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOfGalAct
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_04.hex_88.Thm_GlobalTheory_T_evenCubicalTrivialisation_descended_closedTorus
import Theorems.hex_5a.hex_79.Thm_GlobalTheory_T_exists_uniformisation_completeLocal_evenOnTorus
import Theorems.hex_7f.hex_d0.Thm_GlobalTheory_T_hasSemiAbelianUniformisation_pullback_injective_local
import Theorems.hex_1b.hex_a6.Thm_GlobalTheory_T_lineBundleIso_genericFibre_descend_finite_ext
import Theorems.hex_d0.hex_ff.Thm_GlobalTheory_T_nonempty_degData_iso_of_galoisDescendedGroup
import Theorems.hex_83.hex_45.Thm_GlobalTheory_T_polarised_generic_fibre_descends_galois
import Theorems.hex_23.hex_4b.Thm_GlobalTheory_T_uniformisationBundle_descends_along_galoisExtension
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum
namespace GlobalTheory.Mum
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (R' : Type) [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ρ : R →+* R'), FinExt ρ → IsGal ρ → ∀ (D : DegData R (maximalIdeal R)) (D' : DegData R' (maximalIdeal R')) (hD : IsPullDeg ρ D.toPre D'.toPre) (A' : PolAV (Sp (FractionRing R'))) (G' : Over (Sp R')) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ (U' : Unif (maximalIdeal R') D' A' G'), ∀ (a : GalAct ρ hD U') (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (β : G'.left ⟶ G.left), IsSemiAbelian G → IsGrpPullback G' G (spMap ρ) β → (∀ σ, a.act σ ≫ β = β) → Has D := by
  intro R _ _ _ hR R' _ _ _ ρ hfin hgal D D' hD A' G' _ _ hS' U' a G _ _ β hS pb hinv
  obtain ⟨A, gen, κ, hgen, hκ, hLA⟩ := GlobalTheory.T.polarised_generic_fibre_descends_galois R hR R' ρ hfin hgal D D' hD A' G' hS' U' a G β hS pb hinv
  obtain ⟨P, hP⟩ := GlobalTheory.T.uniformisationBundle_descends_along_galoisExtension R hR R' ρ hfin hgal D D' hD A' G' hS' U' a G β hS pb hinv
  have hAP := GlobalTheory.T.lineBundleIso_genericFibre_descend_finite_ext R hR R' ρ hfin G' G β hS' hS pb A gen κ hgen hκ U'.LG.L U'.LG.isLB hLA P hP
  have hev := GlobalTheory.T.evenCubicalTrivialisation_descended_closedTorus R hR R' ρ hfin hgal D D' hD A' G' hS' U' a G β hS pb hinv P hP
  obtain ⟨D₁, U₁, hLG, -⟩ := GlobalTheory.T.exists_uniformisation_completeLocal_evenOnTorus R hR G P hS hev A gen hgen hAP
  have hP₁ : LBIso U'.LG.L (U₁.LG.L.pull β) := by rw [hLG]; exact hP
  have h₁ := GlobalTheory.T.nonempty_degData_iso_of_galoisDescendedGroup R hR R' ρ hfin hgal D D' hD A' G' hS' U' a G β hS pb hinv A D₁ U₁ hP₁
  exact GlobalTheory.T.hasSemiAbelianUniformisation_pullback_injective_local R R (RingHom.id R) hR.1 hR.1 Function.injective_id inferInstance D₁ D h₁
    ⟨G, inferInstance, inferInstance, A, hS, ⟨U₁⟩⟩
end GlobalTheory.Mum
