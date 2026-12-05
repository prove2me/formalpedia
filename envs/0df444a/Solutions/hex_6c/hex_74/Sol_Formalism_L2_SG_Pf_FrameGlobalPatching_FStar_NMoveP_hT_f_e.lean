-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP.hT_f_e
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:28:59.215126+00:00
-- url     : https://prove2.me/submissions/77c2ebce-7b1d-4c97-8c39-0d7192e1a89f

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
theorem solution {T : E} (F : FlagG S r T) (a : Fin (r + 1)) (c : Fin r) : S.hT (F.fvec a) (F.e c) = 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) a
  · rw [fvecL]; exact PI.UnitaryGroupMassFormula.BetaLUniq.GN.hT_z_e F c
  · rw [fvecC]; exact F.e_iso i c
