-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_iso_locF__e1ae93102a95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:52:10.043556+00:00
-- url     : https://prove2.me/submissions/961e1f19-be0a-4690-829a-d0669d219b5b

import Mathlib
import Definitions.hex_01.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfC
import Definitions.hex_b1.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfH
import Definitions.hex_5e.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGenLoc
import Definitions.hex_09.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfD
import Theorems.hex_62.hex_42.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInB_fvec_castSucc
import Theorems.hex_db.hex_1b.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_bcP
import Theorems.hex_60.hex_dc.Thm_PI_FRS_fvec_castSucc
import Theorems.hex_3d.hex_b3.Thm_PI_FRS_fvec_last
import Theorems.hex_9a.hex_6b.Thm_PI_PairCorankPos_W_hT_swap
import Theorems.hex_81.hex_88.Thm_PI_ScalarPairDr_W_fvec_castSucc
import Theorems.hex_08.hex_44.Thm_PI_ScalarPairDr_W_fvec_last
import Theorems.hex_35.hex_e5.Thm_PI_ScalarPairDr_W_hT_swap
import Theorems.hex_23.hex_86.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_castSucc
import Theorems.hex_a3.hex_a5.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_last
import Theorems.hex_40.hex_49.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_z_orth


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
open LprND
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution (p : PlF D) {T' : D.host.E} (F' : LFlag (VS D) D.R.rS T') :
    Iso' (locH Zd p) (locF' Zd p F') := by
  intro a b hab
  show (locH Zd p).h ((TermLoc.sgnP' D p a * frFac Zd.δ p a) • baseChange₂ D p (frame F' a))
    ((TermLoc.sgnP' D p b * frFac Zd.δ p b) • baseChange₂ D p (frame F' b)) = 0
  rw [Formalism.L2.SG.Pf.ScalarFramePf.h_bcP]
  have h0 : brS (VS D) (frame F' a) (frame F' b) = 0 := by
    unfold brS
    rcases hab with ha | hb
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 ha
      rw [PI.ScalarPairDr.W.hT_swap]
      have e : (VS D).hT (frame F' i.castSucc) (frame F' b) = 0 := by
        show (VS D).hT (F'.fl.fvec i.castSucc) (F'.fl.fvec b) = 0
        rw [PI.UnitaryGroupMassFormula.BetaLUniq.GN.fvec_castSucc]
        refine Fin.lastCases ?_ (fun j => ?_) b
        · rw [PI.UnitaryGroupMassFormula.BetaLUniq.GN.fvec_last]; exact F'.fl.z_orth i
        · rw [PI.UnitaryGroupMassFormula.BetaLUniq.GN.fvec_castSucc]; exact F'.fl.e_iso i j
      rw [e, star_zero]
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hb
      show (VS D).hT (F'.fl.fvec j.castSucc) (F'.fl.fvec a) = 0
      rw [PI.UnitaryGroupMassFormula.BetaLUniq.GN.fvec_castSucc]
      refine Fin.lastCases ?_ (fun i => ?_) a
      · rw [PI.UnitaryGroupMassFormula.BetaLUniq.GN.fvec_last]; exact F'.fl.z_orth j
      · rw [PI.UnitaryGroupMassFormula.BetaLUniq.GN.fvec_castSucc]; exact F'.fl.e_iso j i
  rw [h0, map_zero, mul_zero]
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
