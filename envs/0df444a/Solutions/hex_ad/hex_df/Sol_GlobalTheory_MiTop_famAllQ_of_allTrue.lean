-- Prove2me | solution 1 for GlobalTheory.MiTop.famAllQ_of_allTrue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T10:00:33.570315+00:00
-- url     : https://prove2.me/submissions/f5d014a5-dbce-4e57-a0e4-b0693d1569aa

import Mathlib
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_09.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCentralBottomDatumStatement
import Definitions.hex_ff.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFamilyInvarianceStatement
import Definitions.hex_48.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFamilyColumnDataStatement
import Definitions.hex_11.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FamilyLinkDownwardStatement
import Definitions.hex_d7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AllTrueFamilyDatumStatement
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FamilyLinkOntoStatement
import Definitions.hex_58.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFamilyPropertyStatement
import Definitions.hex_c7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConsistentRowChoicesStatement
import Definitions.hex_49.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinkZeroOfChartZeroStatement
import Definitions.hex_9c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FamilyRowsColumnsValidStatement
import Definitions.hex_8a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFamilyRowData
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_27.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx3_bot
import Theorems.hex_fb.hex_8c.Thm_Formalism_FourierDecayAlt_P_Mx4_bot
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_04.hex_4c.Thm_GlobalTheory_RepsObj_row
import Theorems.hex_e9.hex_88.Thm_GlobalTheory_T_all_true_family_datum
import Theorems.hex_18.hex_19.Thm_GlobalTheory_T_exists_central_bottom_datum
import Theorems.hex_50.hex_66.Thm_GlobalTheory_T_exists_consistent_row_choices
import Theorems.hex_27.hex_f0.Thm_GlobalTheory_T_family_link_downward
import Theorems.hex_49.hex_07.Thm_GlobalTheory_T_family_link_onto
import Theorems.hex_df.hex_8b.Thm_GlobalTheory_T_family_rows_columns_valid
import Theorems.hex_bc.hex_02.Thm_GlobalTheory_T_link_zero_of_chart_zero
import Theorems.hex_9e.hex_17.Thm_GlobalTheory_T_true_geometry_family_column_data
import Theorems.hex_c8.hex_9a.Thm_GlobalTheory_T_true_geometry_family_invariance
import Theorems.hex_db.hex_b7.Thm_GlobalTheory_T_true_geometry_family_property
import Theorems.hex_67.hex_72.Thm_GlobalTheory_UnipRead_col
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2e.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hcol
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Mem.Col2 ValuativeRel IsLocalRing
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MiTop
namespace GlobalTheory.MiTop
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.StrongApproxSU → ∀ {B : GlobalTheory.Mem.Base} {X : GlobalTheory.Mem.PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts} {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX} (W : RealPack ex), AllTrue W → 1 ≤ B.R.rS → GlobalTheory.ChainOnto.OntoAll (I.rec7 l Z) → FamAllQ W := by
  intro hCD hDS hHC hSA B X I l Z L hT Gi Gl Kc Yd cX ex W hA hr ho
  have hpk := hA.pk
  obtain ⟨z, hzC, hzZ, hz⟩ := GlobalTheory.T.exists_central_bottom_datum W hpk hr
  refine ⟨z, hzC, hzZ, fun u => ?_⟩
  obtain ⟨a, haI, haT, haO, haF⟩ := GlobalTheory.T.all_true_family_datum hDS hHC hSA W hA u
  obtain ⟨row, hrI, hrS⟩ := GlobalTheory.T.exists_consistent_row_choices hCD W u hpk a.g
  have hcol := fun k => GlobalTheory.T.true_geometry_family_invariance hDS hHC W hA u a haI haT haO k row hrI hrS
  obtain ⟨col, hOK, hLaws, hCZ, hTail, hComm, hRat⟩ :=
    GlobalTheory.T.true_geometry_family_column_data hDS hHC hSA W hA u a haI haT row hrI hrS hcol
  have hc : (a.fam row col).c.Is := (GlobalTheory.T.family_rows_columns_valid hDS hHC W u hpk (a.fam row col) hOK).1
  have hPl := GlobalTheory.T.true_geometry_family_property W hA u a haI haT row col hc
  obtain ⟨d, hdB, hdb, hdz⟩ := hz u (a.fam row col) a.d.B hPl haF
  refine ⟨a.fam row col, d, hdz, hLaws, ?_, hTail, GlobalTheory.T.family_link_downward W u hpk _ hOK, GlobalTheory.T.family_link_onto W u hpk ho _ hOK, hComm, hRat⟩
  refine GlobalTheory.T.link_zero_of_chart_zero W u (a.fam row col) d hCZ (fun h₀ => ?_) hdb
  rw [hdB]
  exact haI.bot.1 h₀
end GlobalTheory.MiTop
