-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.span_bcP_X
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:31.601592+00:00
-- url     : https://prove2.me/submissions/b7071b50-6f6c-4cc0-8375-50b21c834bf7

import Mathlib
import Definitions.hex_c6.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemOfBcPMem
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_43.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IotaFIntMem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_72.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocEqOfLocFEq
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Theorems.hex_b6.hex_ae.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_exists_baseChange_flagVector_eq_smul
import Theorems.hex_c0.hex_aa.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_frame_cs
import Theorems.hex_81.hex_fb.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__eq_b16dfa8f538c
import Theorems.hex_25.hex_45.Thm_P2M_Formalism_L2_SG_Pf_LocalDenominators_baseChange_smul__61787e781e93
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
theorem solution {T' : D.host.E} (F' : LFlag (VS D) D.R.rS T') :
    Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (Xsp F' : Set (VS D).V)) =
      Submodule.span (D.s.atP p).Ep (Set.range fun a : Fin D.R.rS => locF' Zd p F' a.castSucc) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Submodule.span D.host.E (Set.range F'.fl.e) := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨w, hw⟩ := exists_baseChange_flagVector_eq_smul Zd p F' a
      rw [SetLike.mem_coe, hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | zero => rw [SetLike.mem_coe, map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [SetLike.mem_coe, map_add]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [SetLike.mem_coe, Formalism.L2.SG.Pf.LocalDenominators.baseChange_smul₂]
      exact Submodule.smul_mem _ _ hy
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    show locF' Zd p F' a.castSucc ∈ _
    rw [locF'_eq, frame_cs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F'.fl.e a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩)
