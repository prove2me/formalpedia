-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.z_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:22:45.450893+00:00
-- url     : https://prove2.me/submissions/cbcf28cd-30d2-4492-9b64-f9bec6835c3d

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
import Theorems.hex_36.hex_66.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_last_coord_mem
import Theorems.hex_68.hex_42.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_int_of_loc
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3a.hex_e4.Thm_Formalism_L2_SG_Pf_LocalDenominators_hO
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_45.hex_ce.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__last_ed1031c9aad2
import Theorems.hex_25.hex_45.Thm_P2M_Formalism_L2_SG_Pf_LocalDenominators_baseChange_smul__61787e781e93
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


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
    (hprim : ∀ p, (locH Zd p).Prim (lattice₂ D Zd.M p Λ₂) (locF' Zd p F')) :
    ∀ c : D.host.E, c • F'.fl.z ∈ Lsub Λ₂ F' → ∃ o : 𝓞 D.host.E, (o : D.host.E) = c := by
  intro c hc
  obtain ⟨hsup, -⟩ := Submodule.mem_inf.1 hc
  obtain ⟨l, hl, x, hx, hlx⟩ := Submodule.mem_sup.1 hsup
  have hlΛ : l ∈ Λ₂ := (Submodule.mem_inf.1 hl).1
  have hxX : x ∈ Xsp F' := hx
  have hloc : ∀ p, (D.s.atP p).ιE c ∈ (D.s.atP p).O := by
    intro p
    have hy : baseChange₂ D p x ∈ Submodule.span (D.s.atP p).Ep (Set.range fun a : Fin D.R.rS => locF' Zd p F' a.castSucc) := by
      rw [← span_bcP_X Zd p F']
      exact Submodule.subset_span ⟨x, hxX, rfl⟩
    have hly : baseChange₂ D p l = (D.s.atP p).ιE c • locF' Zd p F' (Fin.last D.R.rS) - baseChange₂ D p x := by
      rw [locF'_last, ← Formalism.L2.SG.Pf.LocalDenominators.baseChange_smul₂, ← map_sub, ← hlx, add_sub_cancel_right]
    have hc' := last_coord_mem (K := (D.s.atP p).Ep) (O := (Zd.M p).L.O) (lattice₂ D Zd.M p Λ₂) (locF' Zd p F')
      (hprim p).2.1 (hprim p).2.2 ((D.s.atP p).ιE c) (baseChange₂ D p x) (baseChange₂ D p l) hy
      (Submodule.subset_span ⟨l, hlΛ, rfl⟩) hly
    rw [← Formalism.L2.SG.Pf.LocalDenominators.hO Zd p]
    exact hc'
  exact ⟨⟨c, int_of_loc c hloc⟩, rfl⟩
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
