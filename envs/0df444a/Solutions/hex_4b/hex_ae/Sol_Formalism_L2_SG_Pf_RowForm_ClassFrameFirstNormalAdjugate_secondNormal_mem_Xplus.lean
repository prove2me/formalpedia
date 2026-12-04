-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate.secondNormal_mem_Xplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:05:10.996594+00:00
-- url     : https://prove2.me/submissions/5ed8788b-8914-4cf8-9195-70b7d652976f

import Mathlib
import Definitions.hex_e6.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_SecondNormalTransport
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Definitions.hex_90.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_FrameZEqLinZu
import Theorems.hex_ef.hex_73.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_secondNormal_eq_adjugate
import Theorems.hex_03.hex_59.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_sum_mem_xplus
import Theorems.hex_1d.hex_c2.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_toV_combL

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
  Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
theorem _root_.solution : Formalism.L2.SG.Pf.Level.toV X (x2E X u u' (Mof X Y u u' s)) ∈ (X.Fu u).Xplus := by
  rw [secondNormal_eq_adjugate, toV_combL]
  exact sum_mem_xplus _ _
end Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
