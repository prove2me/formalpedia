-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP.hT_f_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:43:45.37263+00:00
-- url     : https://prove2.me/submissions/94af8d26-a552-48b6-8842-09d7ee2b8fdc

import Mathlib
import Definitions.hex_0a.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFwd
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Theorems.hex_77.hex_fc.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_fvecC
import Theorems.hex_d4.hex_e6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_fvecL
import Theorems.hex_98.hex_65.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_hT_z_e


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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
variable {S} {r : ℕ}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
theorem _root_.solution {T : E} (F : FlagG S r T) (a : Fin (r + 1)) (c : Fin r) : S.hT (F.fvec a) (F.e c) = 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) a
  · rw [fvecL]; exact PI.UnitaryGroupMassFormula.BetaLUniq.GN.hT_z_e F c
  · rw [fvecC]; exact F.e_iso i c
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
