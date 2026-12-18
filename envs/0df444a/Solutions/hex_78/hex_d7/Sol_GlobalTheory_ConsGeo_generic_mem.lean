-- Prove2me | solution 1 for GlobalTheory.ConsGeo.generic_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:55:36.728001+00:00
-- url     : https://prove2.me/submissions/3c8c0685-fd8d-4cc7-b956-28fbfdcab3c3

import Mathlib
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_9f.hex_49.Def_Development_AutomorphicArithmetic_DivisorFrames_IntersectionNumbersAgreeModel
import Definitions.hex_2f.hex_bd.Def_Development_AutomorphicArithmetic_DivisorFrames_DegreeMatchingFamilies
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicArithmetic_DivisorFrames_IntersectionNumberBaseChange
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericFibreOpenProjective
import Definitions.hex_75.hex_74.Def_Development_AutomorphicArithmetic_DivisorFrames_PointsGenericFibreComponents
import Definitions.hex_05.hex_ea.Def_Development_AutomorphicArithmetic_DivisorFrames_FunctionFieldEssFiniteTypeInt
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicArithmetic_DivisorFrames_NonemptyLevelStructure
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelPointCount
import Definitions.hex_15.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagCompactPoint
import Definitions.hex_20.hex_c4.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingFlag
import Definitions.hex_c1.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingMetric
import Definitions.hex_ba.hex_26.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagMultiplicity
import Definitions.hex_1a.hex_94.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagPrime
import Definitions.hex_21.hex_ad.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsSum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Vert
open GlobalTheory GlobalTheory.ConsGeo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {O : Type} [CommRing O] {β : O →+* i₀.c.F} {T : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model (Xo i₀.l) i₀.c β}
  {F : Type} [Field F] {e : F ≃+* i₀.c.F}
namespace GlobalTheory.ConsGeo
theorem _root_.solution (C : FlagCpt T e) : C.π (genericPoint C.Y.X) ∈ Set.range T.jQ := by
  letI := (constF e C.Y).toAlgebra
  have e1 := Scheme.Hom.comp_apply (genericPt C.Y) C.π (closedPoint C.Y.Fn)
  have e2 := Scheme.Hom.comp_apply (GlobalTheory.AllWt.ptF C.y0) T.jQ (closedPoint C.Y.Fn)
  rw [C.y0_x] at e2
  have h1 := e1.symm.trans e2
  have h2 : (genericPt C.Y) (closedPoint C.Y.Fn) = genericPoint C.Y.X := Scheme.fromSpecStalk_closedPoint
  rw [h2] at h1
  exact ⟨_, h1.symm⟩
end GlobalTheory.ConsGeo
