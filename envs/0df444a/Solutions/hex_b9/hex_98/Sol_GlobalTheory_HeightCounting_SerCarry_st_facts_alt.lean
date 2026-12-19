-- Prove2me | solution 1 for GlobalTheory.HeightCounting.SerCarry.st_facts_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:48:00.769608+00:00
-- url     : https://prove2.me/submissions/d5eb0647-3e25-478c-8261-45c5b15dfb9d

import Definitions.hex_37.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Lb1OfRestagingBound
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_0b.hex_42.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SameGaloisLevelExists
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_a7.hex_79.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_StFacts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_2c.hex_a3.Thm_Formalism_L2_Col_Val_rat
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_cf.hex_ee.Thm_GlobalTheory_SeriesTie_ExportTie_rat
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_8e.hex_20.Thm_GlobalTheory_TwInputs_Move_RealMove_Sb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerCarry
open GlobalTheory.HeightCounting.SerMove GlobalTheory.Mem.R3.Tr
namespace GlobalTheory.HeightCounting.SerCarry
theorem _root_.solution {hL : _root_.UpperTheory.Zero.LLC.RecTExists} {K : Ctx} {B : Base} {f : Top.Fr B.toPre} {T : TwDat B} {w : ColW B f T}
    {P : Pre2 K w} {x : St P} (l : _root_.GlobalTheory.HeightCounting.Up.IntermediateLevel hL x) (g : Geo x) (hg : GlobalTheory.RealGeo.InGeo g) (a : BigHost (Dof x)) :
    HkAd (sideAt x g hg a) l.rat.In.Sb ((l.rat.In.hL)) ∧ KeepsMat (D := Dof x) fun i => (l.mt.ad.PV i).ψ :=
  ⟨(l.rat.rat.hecke), x.r.Y.hF, l.mt.ad.id⟩
end GlobalTheory.HeightCounting.SerCarry
