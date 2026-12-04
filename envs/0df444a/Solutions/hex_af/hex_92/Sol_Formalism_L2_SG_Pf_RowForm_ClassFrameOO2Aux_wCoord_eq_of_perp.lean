-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.wCoord_eq_of_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:36:05.563734+00:00
-- url     : https://prove2.me/submissions/7abf6073-06ab-44e2-b8f1-15f3868df18b

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Theorems.hex_f3.hex_d4.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_add
import Theorems.hex_f6.hex_2b.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_smul
import Theorems.hex_51.hex_fc.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_sub__4679b82e65ea
import Theorems.hex_c1.hex_49.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_perp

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open Module
open scoped Matrix
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
theorem _root_.solution (w : D.what₂.Word) (v : NumberField.InfinitePlace X.B.I.F) (x y : Fin X.B.I.n → X.B.I.E)
    (h : x - y ∈ WperpE X w) :
    Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr w v) (rv X.B.I v x) =
      Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr w v) (rv X.B.I v y) := by
  have h0 := wCoord_perp X w v _ h
  rw [rv_sub', show rv X.B.I v x - rv X.B.I v y = rv X.B.I v x + (-1 : ℂ) • rv X.B.I v y by
    rw [neg_one_smul, sub_eq_add_neg], wCoord_add, wCoord_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0
end Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
