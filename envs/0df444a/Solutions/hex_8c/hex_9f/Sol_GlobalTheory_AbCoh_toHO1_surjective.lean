-- Prove2me | solution 1 for GlobalTheory.AbCoh.toHO1_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:18:35.058563+00:00
-- url     : https://prove2.me/submissions/73fcf896-2ccf-4f93-a875-9b35f82a36d9

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeOneFormFrameAndSquareStatement
import Definitions.hex_2d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeGlobalOneFormsClosedStatement
import Definitions.hex_b4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWedgePrimitiveOneFormsEqZeroAbelianSchemeStatement
import Definitions.hex_d9.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectionSumWedgeCurvatureAbelianSchemeStatement
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCurvatureClosednessRelationsAddStatement
import Definitions.hex_7f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureSumWedgeWellDefinedAndDeRhamLiftStatement
import Definitions.hex_44.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionCurvatureSumWedgeSemilinearPullbackStatement
import Definitions.hex_28.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveH1StructureAbelianStatement
import Definitions.hex_af.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamToStructureH1Surjective
import Theorems.hex_17.hex_b1.Thm_GlobalTheory_AbCoh_wsum_append
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d6.hex_50.Thm_GlobalTheory_T_abelianScheme_globalOneForms_closed
import Theorems.hex_82.hex_50.Thm_GlobalTheory_T_abelianScheme_oneFormFrame_and_square
import Theorems.hex_0f.hex_b2.Thm_GlobalTheory_T_connectionCurvatureSumWedge_semilinearPullback
import Theorems.hex_09.hex_e0.Thm_GlobalTheory_T_curvatureSumWedge_wellDefined_and_deRhamLift
import Theorems.hex_3e.hex_14.Thm_GlobalTheory_T_derivativeCurvatureClosedness_relations_add
import Theorems.hex_c0.hex_4e.Thm_GlobalTheory_T_exists_connection_sumWedgeCurvature_abelianScheme
import Theorems.hex_69.hex_75.Thm_GlobalTheory_T_primitive_h1_structure_abelian
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_T_sum_wedge_primitive_oneForms_eq_zero_abelianScheme
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AbCoh
namespace GlobalTheory.AbCoh
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → Function.Surjective (toHO1 A.hom) := by
  intro R _ A _ g hA hg x
  obtain ⟨m, u, v, hx⟩ := GlobalTheory.T.exists_connection_sumWedgeCurvature_abelianScheme R A g hA hg x
  obtain ⟨-, -, hAA, hgAA⟩ := GlobalTheory.T.abelianScheme_oneFormFrame_and_square R A g hA hg
  have hcl : Closed1 (OAff (A ⊗ A).hom) = ⊤ := GlobalTheory.T.abelianScheme_globalOneForms_closed R (A ⊗ A) (g + g) hAA hgAA
  have hμ := GlobalTheory.T.connectionCurvatureSumWedge_semilinearPullback R R _ _ A.hom (A ⊗ A).hom (RingHom.id R) (μ[A]).left (ovw μ[A]) x m u v hx
  have h1 := GlobalTheory.T.connectionCurvatureSumWedge_semilinearPullback R R _ _ A.hom (A ⊗ A).hom (RingHom.id R) (fst A A).left (ovw (fst A A)) x m u v hx
  have h2 := GlobalTheory.T.connectionCurvatureSumWedge_semilinearPullback R R _ _ A.hom (A ⊗ A).hom (RingHom.id R) (snd A A).left (ovw (snd A A)) x m u v hx
  have hsum := (GlobalTheory.T.derivativeCurvatureClosedness_relations_add R _ (OAff (A ⊗ A).hom)).2.1 _ _ m m _ _ _ _ h1 h2
  have hprim : pullHO1 (ovw μ[A]) x = pullHO1 (ovw (fst A A)) x + pullHO1 (ovw (snd A A)) x :=
    GlobalTheory.T.primitive_h1_structure_abelian R A g hA hg x
  rw [← hprim] at hsum
  have heq := (GlobalTheory.T.curvatureSumWedge_wellDefined_and_deRhamLift R _ (OAff (A ⊗ A).hom)).1 hcl _ m (m + m) _ _ _ _ hμ hsum
  rw [wsum_append] at heq
  have h0 : wsum (OAff A.hom) u v = 0 := GlobalTheory.T.sum_wedge_primitive_oneForms_eq_zero_abelianScheme R A g hA hg m u v heq
  exact (GlobalTheory.T.curvatureSumWedge_wellDefined_and_deRhamLift R _ (OAff A.hom)).2 x m u v hx h0
end GlobalTheory.AbCoh
