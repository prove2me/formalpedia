-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.lprPart_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:04:38.234317+00:00
-- url     : https://prove2.me/submissions/032889a0-8a50-4f21-95a3-1f78b89e2e57

import Mathlib
import Definitions.hex_04.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInB
import Definitions.hex_58.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfB
import Definitions.hex_01.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfC
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_9a.hex_b3.Thm_Formalism_MainNotions_S_Loc_HermSp_LprU_psi_unique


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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc.HermSp.LprU
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
variable {u u' F0 what₂}
set_option maxHeartbeats 800000
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution (hE : LprExist Zd u u' F0 what₂) (hN : LprNondeg Zd u u' F0 what₂) : LprPart Zd u u' F0 what₂ := by
  intro hrows γ Z hC F' hP p ψ hI hz
  obtain ⟨ψ₀, hI₀, hz₀, hL, hι⟩ := hE hrows γ Z hC F' hP p
  obtain ⟨n1, n2, d1, d2, k1, k2⟩ := hN hrows γ Z hC F' hP p
  have h : ψ = ψ₀ := psi_unique (H := locH Zd p) (tLoc Zd p γ)
    ⟨⊥, (tLoc Zd p γ).f, locF' Zd p F', (tLoc Zd p γ).T, (tLoc Zd p γ).T'⟩ (LinearEquiv.refl _ _) ψ ψ₀
    n1 n2 d1 d2 k1 k2 hI hI₀ hz hz₀
  rw [h]
  exact ⟨hL, hι⟩
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
