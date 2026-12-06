-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.xlam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:10.933478+00:00
-- url     : https://prove2.me/submissions/d7ff7cc4-69a3-47c4-9463-43d92de07b58

import Mathlib
import Definitions.hex_c6.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemOfBcPMem
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_43.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IotaFIntMem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_72.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocEqOfLocFEq
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Theorems.hex_97.hex_8e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_span_bcP_X
import Theorems.hex_46.hex_9b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_latP_XS
import Theorems.hex_4c.hex_75.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_inter_span_eq
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_ee.hex_23.Thm_Formalism_L2_SG_Pf_Cnt_R3_XS_fg
import Theorems.hex_9b.hex_4b.Thm_Formalism_L2_SG_Pf_eq_of_locP
import Theorems.hex_cb.hex_f5.Thm_Formalism_L2_SG_Pf_locEqC_holds
import Theorems.hex_73.hex_43.Thm_Formalism_L2_SG_Pf_locSatC_holds
import Theorems.hex_03.hex_b7.Thm_PI_TCS_TrE_toO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdCut
open Formalism.L2.SG.Pf.AtPt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution {T' : D.host.E} (F' : LFlag (VS D) D.R.rS T') (Λ₂ : Submodule (𝓞 D.host.E) (VS D).V)
    (hlat : Submodule.IsLattice D.host.E Λ₂)
    (hprim : ∀ p, (locH Zd p).Prim (lattice₂ D Zd.M p Λ₂) (locF' Zd p F')) :
    XLam Λ₂ F' = XS D F'.fl := by
  have hloc : ∀ p, lattice₂ D Zd.M p (XLam Λ₂ F') = lattice₂ D Zd.M p (XS D F'.fl) := by
    intro p
    apply SetLike.ext'
    have hsat := Formalism.L2.SG.Pf.locSatC_holds D Zd p Λ₂ (Xsp F') hlat.fg
    rw [show XLam Λ₂ F' = Λ₂ ⊓ toO (VS D) (Xsp F') from rfl, hsat, span_bcP_X Zd p F', latP_XS Zd p F']
    exact inter_span_eq _ _ (hprim p).1 (hprim p).2.1 (hprim p).2.2
  apply Formalism.L2.SG.Pf.eq_of_locP
  intro P
  haveI := P.isPrime
  have hfg1 : (XLam Λ₂ F').FG := Submodule.FG.of_le hlat.fg inf_le_left
  have hfg2 : (XS D F'.fl).FG := Formalism.L2.SG.Pf.Cnt.R3.XS_fg D F'.fl
  exact ((Formalism.L2.SG.Pf.locEqC_holds D Zd (Formalism.L2.SG.Pf.LocalDenominators.plOf (D := D) P.asIdeal P.isMaximal) _ _ hfg1 hfg2).1
    (hloc _)) P rfl
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
