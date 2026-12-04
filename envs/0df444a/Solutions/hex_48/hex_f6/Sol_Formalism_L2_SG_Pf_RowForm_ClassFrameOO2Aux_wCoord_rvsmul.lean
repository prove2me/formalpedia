-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.wCoord_rvsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:15:05.435137+00:00
-- url     : https://prove2.me/submissions/7b347cc2-a5e4-4920-8500-5b45616fe47d

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Theorems.hex_f6.hex_2b.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_smul
import Theorems.hex_3b.hex_a6.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_smul___9a4532ceb550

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
variable (u u' : D.what₂.Word) (v : NumberField.InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
theorem _root_.solution {k : ℕ} (wb : Fin k → Fin X.B.I.n → ℂ) (c : X.B.I.E) (x : Fin X.B.I.n → X.B.I.E) :
    X.B.I.φ v c • Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) wb (rv X.B.I v x) =
      Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) wb (rv X.B.I v (c • x)) := by
  rw [rv_smul'', wCoord_smul]
end Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
