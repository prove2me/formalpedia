-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Fin3.frL_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:06:02.703954+00:00
-- url     : https://prove2.me/submissions/2d2498f9-4678-42d9-81f0-5255d3974ece

import Mathlib
import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
import Definitions.hex_60.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetupLGood
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_20.hex_0f.Thm_GlobalTheory_MatchParts_rank_le
import Theorems.hex_15.hex_77.Thm_GlobalTheory_PointLawsEdge_rank_le
import Theorems.hex_8c.hex_e5.Thm_GlobalTheory_QNormal_rank_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Fin3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top
  GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {P : Pre2 K w}
variable {x : St P} (L : LocAll (lay0 (Dof x)))
namespace GlobalTheory.HeightCounting.Fin3
theorem _root_.solution {S U : Formalism.BasicNotions.TH.HSp (Dof x)} {F : GlobalTheory.ExportSeries.Frame S U} (h : F.Good) : (frL L F).Good :=
  { rank_le := (by with_unfolding_all exact (h.rank_le :))
    onbS := (by with_unfolding_all exact (h.onbS :))
    cartT := (by with_unfolding_all exact (h.cartT :))
    onbT := (by with_unfolding_all exact (h.onbT :))
    sdS := (by with_unfolding_all exact (h.sdS :))
    sdT := (by with_unfolding_all exact (h.sdT :))
    frS := (by with_unfolding_all exact (h.frS :))
    frT := (by with_unfolding_all exact (h.frT :))
    vac := by (((try
    delta
      Formalism.IndefR.Links.RealDat.chain_vY Formalism.IndefR.Links.RealDat.models_HE Formalism.IndefR.Links.RealDat.thP_vP Formalism.IndefR.Links.RealDat.cw_ItX Formalism.IndefR.Links.RealDat.cw_ItY Formalism.IndefR.Links.RealDat.chain_vX Formalism.IndefR.Datum.IsStepVecOf
      Formalism.IndefR.Links.RealDat.models_HW Formalism.IndefR.Links.RealDat.EEat Formalism.IndefR.Links.RealDat.ex_ItX Formalism.IndefR.Links.RealDat.ex_ItY Formalism.IndefR.Links.RealDat3.full_P Formalism.IndefR.Links.RealDat3.full_X
      Formalism.IndefR.WeilFull.RealAtO Formalism.IndefR.WeilFull.SphInertAtO Formalism.IndefR.Links.RealDat3.full_Y Formalism.IndefR.Links.RealDat3.in_tie Formalism.IndefR.Links.RealDat.thP_pt_theta Formalism.IndefR.Datum.IsThPVecOf
      Formalism.IndefR.Links.RealDat.thP_ωP Formalism.IndefR.Links.RealDat.PItX Formalism.IndefR.Links.RealDat.PItY Formalism.IndefR.Links.RealDat.chain_ptX Formalism.IndefR.Links.RealDat.chain_ptY Formalism.IndefR.Datum.IsThetaAt Formalism.IndefR.Datum.IsVacO
      Formalism.IndefR.Links.RealDat.chain_ωX Formalism.IndefR.Links.RealDat.chain_ωY Formalism.IndefR.Links.RealDat.Wall Formalism.IndefR.Mult.goodPart Formalism.IndefR.Links.RealDat.fam_tie); ((
      (try rewrite [GlobalTheory.Mem.R3.Tr.mult_eq x.o.Z (oL x L).Z])
      (try rewrite [GlobalTheory.Mem.R3.Tr.thetaFun_eq x.o.Z (oL x L).Z])
      (try rewrite [GlobalTheory.Mem.R3.Tr.vacuum_eq x.o.Z (oL x L).Z])
      (try rewrite [GlobalTheory.Mem.R3.Tr.placeModel_eq x.o.Z (oL x L).Z])
      (try rewrite [GlobalTheory.Mem.R3.Tr.itW_eq x.o.Z (oL x L).Z])
      (try rewrite [GlobalTheory.Mem.R3.Tr.pairSetup_eq x.o.Z (oL x L).Z])
      (try rewrite [GlobalTheory.Mem.R3.Tr.inertTie_eq x.o.Z (oL x L).Z])
      (try rewrite [GlobalTheory.Mem.R3.Tr.famTie_eq x.o.Z (oL x L).Z])
      (try rewrite [GlobalTheory.Mem.R3.Tr.weilDatum_eq x.o.Z (oL x L).Z])
      (try rewrite [GlobalTheory.Mem.R3.Tr.weilFull_eq x.o.Z (oL x L).Z]))); (exact (h.vac :)))) }
end GlobalTheory.HeightCounting.Fin3
