-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate.orthogonal_ofV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:55:09.159265+00:00
-- url     : https://prove2.me/submissions/7a2eadf1-d0b3-41f9-9b67-a7aae5bbd502

import Mathlib
import Definitions.hex_e6.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_SecondNormalTransport
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Definitions.hex_90.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_FrameZEqLinZu
import Theorems.hex_e2.hex_cc.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_toV_famE
import Theorems.hex_16.hex_9c.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameFirstNormalAdjugate_toV_Mfam
import Theorems.hex_1c.hex_9f.Thm_PI_PairCorankPos_W_frame_mem_UUE
import Theorems.hex_47.hex_ed.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memOrthQ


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
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : Submodule.IsLattice D.host.E Λ)
    (hL : IsLift Λ (lf D (X.Fu u))) (hL' : IsLift Λ s.frame) {y : (VS D).V}
    (hy : y ∈ Hp Λ (lf D (X.Fu u)) s.frame) : orthogonalComplementRational X u u' (Mof X Y u u' s) (X.crd y) := by
  have hm := PI.PairCorankPos.W.frame_mem_UUE Λ hΛ (lf D (X.Fu u)) s.frame hL hL'
  have hy' : ∀ x ∈ UUE Λ (lf D (X.Fu u)) s.frame, (VS D).hT x y = 0 := PI.UnitaryGroupMassFormula.ScalEquivGen.memOrthQ.mp hy
  refine ⟨fun a => ?_, fun b => ?_⟩
  · apply X.ιE.injective
    rw [Formalism.L2.SG.Pf.Level.iota_hE, toV_famE, Formalism.L2.SG.Pf.Level.toV_crd, map_zero]
    exact hy' _ (hm (Sum.inl a))
  · apply X.ιE.injective
    rw [Formalism.L2.SG.Pf.Level.iota_hE, toV_Mfam, Formalism.L2.SG.Pf.Level.toV_crd, map_zero]
    exact hy' _ (hm (Sum.inr b))
end Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
