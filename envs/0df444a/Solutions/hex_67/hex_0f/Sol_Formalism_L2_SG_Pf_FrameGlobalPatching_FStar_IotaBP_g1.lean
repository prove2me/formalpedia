-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP.g1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:36:52.623219+00:00
-- url     : https://prove2.me/submissions/d21e11f8-23f0-4745-8ebc-bbc49ca84c08

import Mathlib
import Definitions.hex_44.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIotaA
import Definitions.hex_19.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIotaB
import Theorems.hex_24.hex_69.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_xi_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_7c.hex_cb.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNP_baseChange_mem_localLattice
import Theorems.hex_c5.hex_a7.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_gS_typed
import Theorems.hex_14.hex_63.Thm_Formalism_L2_SG_Pf_LocalDenominators_smul_mem_localLattice
import Theorems.hex_25.hex_45.Thm_P2M_Formalism_L2_SG_Pf_LocalDenominators_baseChange_smul__61787e781e93
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp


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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T)
    (F' : LFlag (VS D) D.R.rS T') (t : Loc.Term (Vp D p) (Zd.M p) D.R.rS) (hLam : t.abelian₂ = lattice₂ D Zd.M p Λ)
    (g : Loc.SplitG (Zd.M p).L) (hs : (Zd.M p).split = some g) {y y' l ξ ξ' : (VS D).V} (hy : y ∈ Λ) (hy' : y' ∈ Λ)
    (hl : l ∈ Λ) (hξ : ξ ∈ XLam Λ F) (hξ' : ξ' ∈ XLam Λ F')
    (heq : y - y' = ((gS D : ℕ) : D.host.E) • l + ξ + ξ')
    (hp1 : baseChange₂ D p (y - ξ) ∈ (locH Zd p).perp ((locH Zd p).X t.f))
    (hp2 : baseChange₂ D p (y' + ξ') ∈ (locH Zd p).perp ((locH Zd p).X t.f')) :
    ((locH Zd p).mkW t.f' ⟨baseChange₂ D p (y' + ξ'), hp2⟩, (locH Zd p).mkW t.f ⟨baseChange₂ D p (y - ξ), hp1⟩) ∈
      (locH Zd p).iotaGraph g t := by
  obtain ⟨w, hw, w', -, he, -⟩ := gS_typed Zd p g hs
  refine ⟨⟨_, hp2⟩, ⟨_, hp1⟩, ?_, ?_, ?_, rfl⟩
  · rw [hLam]; exact BwdNP.baseChange_mem_localLattice Zd (add_mem hy' (xi_mem hξ')) p
  · rw [hLam]; exact BwdNP.baseChange_mem_localLattice Zd (sub_mem hy (xi_mem hξ)) p
  · have hv : y - ξ - (y' + ξ') = ((gS D : ℕ) : D.host.E) • l := by
      rw [show y - ξ - (y' + ξ') = (y - y') - ξ - ξ' by abel, heq]; abel
    have e : baseChange₂ D p (y - ξ) - baseChange₂ D p (y' + ξ') =
        algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) • (w • baseChange₂ D p l) := by
      rw [← map_sub, hv, Formalism.L2.SG.Pf.LocalDenominators.baseChange_smul₂, he, mul_smul]
    show baseChange₂ D p (y - ξ) - baseChange₂ D p (y' + ξ') ∈ _
    rw [e, hLam]
    exact Submodule.subset_span ⟨w • baseChange₂ D p l, Formalism.L2.SG.Pf.LocalDenominators.smul_mem_localLattice Zd p hw (BwdNP.baseChange_mem_localLattice Zd hl p), rfl⟩
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP
