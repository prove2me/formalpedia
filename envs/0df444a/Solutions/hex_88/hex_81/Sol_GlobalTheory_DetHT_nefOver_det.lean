-- Prove2me | solution 1 for GlobalTheory.DetHT.nefOver_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T07:20:34.855488+00:00
-- url     : https://prove2.me/submissions/f98fff5a-0f94-4df2-80ee-883f2a8da191

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
import Definitions.hex_d3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalStatementStatement
import Definitions.hex_c9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalImpliesGeometricStatement
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringPrintsAnyLevelStatement
import Definitions.hex_f7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestPointStatementStatement
import Definitions.hex_5f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameStatementStatement
import Definitions.hex_31.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectingStatementStatement
import Definitions.hex_47.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueStatementStatement
import Definitions.hex_d4.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeStatementStatement
import Definitions.hex_7f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointCountOfEigenCovolumeHypothesesStatement
import Definitions.hex_64.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStatementHoldsStatement
import Definitions.hex_94.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicNormNefIndicators
import Theorems.hex_9f.hex_29.Thm_GlobalTheory_DetHT_nefOver_det_of
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b5.hex_08.Thm_Formalism_G0_TopsWeightFunctionBounds_comb
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_c1.hex_ed.Thm_GlobalTheory_FlagTan_IsWedgeVal_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_d7.hex_69.Thm_GlobalTheory_T_ConnectingStatement
import Theorems.hex_e6.hex_d0.Thm_GlobalTheory_T_CovolumeStatement
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_T_EigenvalueStatement
import Theorems.hex_05.hex_e1.Thm_GlobalTheory_T_ExistsFrameStatement
import Theorems.hex_62.hex_a3.Thm_GlobalTheory_T_RegularLocalStatement
import Theorems.hex_6a.hex_a6.Thm_GlobalTheory_T_TestPointStatement
import Theorems.hex_45.hex_8b.Thm_GlobalTheory_T_anyLevSt_of_covering
import Theorems.hex_28.hex_3f.Thm_GlobalTheory_T_flag_statement_holds
import Theorems.hex_d4.hex_8b.Thm_GlobalTheory_T_point_count_of_eigen_covolume_hypotheses
import Theorems.hex_02.hex_78.Thm_GlobalTheory_T_regular_local_implies_geometric
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.DetHT
namespace GlobalTheory.DetHT
theorem _root_.solution :
    Hypotheses2 → HypothesesH → OnObj fun D O _ _ _ _ => ∀ (c : O.s.Comp) (Q : Finset ℕ) (l : ℕ), l ∈ Q → l.Prime → ∀ (V : Cover (O.var c)) (M : DV.Rt D.what₂.Tau O.N → HermLB V.p), (∀ x, Norms V (M x) (fun z => genAt (O.root0 c Q x).D z) (fun σ y => lnAdl (O.root0 c Q x) σ y) (fun v e y => (O.root0 c Q x).lg v e y)) → ∀ τ : D.what₂.Tau, NefOver (ArInt.comb M fun x => if x.1 = τ then 1 else 0) l ∧ NefOver (ArInt.comb M fun x => if x.1 = τ then -1 else 0) l :=
  fun hP _ => nefOver_det_of (GlobalTheory.T.regular_local_implies_geometric GlobalTheory.T.RegularLocalStatement) (GlobalTheory.T.anyLevSt_of_covering hP) GlobalTheory.T.TestPointStatement GlobalTheory.T.ExistsFrameStatement
    (GlobalTheory.T.point_count_of_eigen_covolume_hypotheses GlobalTheory.T.ConnectingStatement GlobalTheory.T.EigenvalueStatement GlobalTheory.T.CovolumeStatement) GlobalTheory.T.flag_statement_holds
end GlobalTheory.DetHT
