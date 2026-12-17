-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.arTop_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:22.733204+00:00
-- url     : https://prove2.me/submissions/fb31c895-c970-44d5-9b74-956c75db033a

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_19.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithTopOfAdelicIsoStatement
import Definitions.hex_e2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionOfDivisorIsoStatement
import Definitions.hex_f0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIsoSymmStatement
import Definitions.hex_83.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrespondenceStatementStatement
import Definitions.hex_c1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedPointRelationFieldExtStatement
import Definitions.hex_65.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusComponentPointRelationStatement
import Definitions.hex_84.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusPointRelationConverseStatement
import Definitions.hex_ac.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationValuationExtendsStatement
import Definitions.hex_8f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedIsoGenericRelationStatement
import Definitions.hex_7c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRelationUnitSymmetricStatement
import Definitions.hex_48.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentTriEquationStatement
import Definitions.hex_4f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationExponentsStatement
import Definitions.hex_e5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationDegreesStatement
import Definitions.hex_80.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriEquationLogIndependent
import Definitions.hex_18.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedLogPushforwardStatement
import Definitions.hex_dc.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationMetric
import Definitions.hex_5d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackRadiusDataStatement
import Definitions.hex_45.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliaryMetricPullbackStatement
import Definitions.hex_57.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHodgeMetricOffBoundaryStatement
import Definitions.hex_a2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedMetricAtAllRadiiStatement
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTwistLevelModel
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_95.hex_47.Thm_GlobalTheory_T_adelic_iso_symm
import Theorems.hex_e0.hex_9a.Thm_GlobalTheory_T_arith_top_of_adelic_iso
import Theorems.hex_41.hex_21.Thm_GlobalTheory_T_intersection_of_divisor_iso
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open CategoryTheory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open AlgebraicGeometry Limits GlobalTheory.Toroidal GlobalTheory.ProjVar GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
namespace GlobalTheory.ShFam.GalCarry
theorem _root_.solution {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y Y' : Var F} {A : Adl C Y} {A' : Adl C Y'}
    {φ : Y.X ≅ Y'.X} {ψ : Y'.Fn →+* Y.Fn} {u : Y.Fnˣ} (h : AdlIso A A' φ ψ u) : A.arTop = A'.arTop := by
  have hd : A.deg = A'.deg := by
    rw [Adl.deg, Adl.deg, GlobalTheory.T.intersection_of_divisor_iso F Y Y' _ _ φ ψ u h.1, h.2.1, h.1.2.2.1]
  obtain ⟨ψ', u', h'⟩ := GlobalTheory.T.adelic_iso_symm F C Y Y' A A' φ ψ u h
  have e : A.IsArTop = A'.IsArTop := funext fun t =>
    propext ⟨GlobalTheory.T.arith_top_of_adelic_iso F C Y' Y A' A φ.symm ψ' u' h' hd.symm t, GlobalTheory.T.arith_top_of_adelic_iso F C Y Y' A A' φ ψ u h hd t⟩
  unfold Adl.arTop
  rw [e]
end GlobalTheory.ShFam.GalCarry
