-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.secondNormal_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:36:00.363884+00:00
-- url     : https://prove2.me/submissions/4c121a74-d624-49fd-8464-adcf4a42477e

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Theorems.hex_04.hex_ee.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_zhat_rat
import Theorems.hex_7a.hex_2d.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_dl_rat
import Theorems.hex_62.hex_a9.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_xUn_rat
import Theorems.hex_48.hex_f6.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_rvsmul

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
theorem _root_.solution (M Mi : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) :
    ClassFrameUnitaryProducts.nrm2 (X.B.I.ε v) (Formalism.L2.SG.RealObj.frm X u 1 v) (Formalism.L2.SG.RealObj.frm X u' 1 v) (rl X v M)
        (rl X v Mi) (X.wfr u' v) = Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr u' v) (rv X.B.I v (nu2E X u u' M Mi)) := by
  unfold ClassFrameUnitaryProducts.nrm2 nu2E
  rw [zhat_rat, dl_rat, xUn_rat, Formalism.L2.SG.Pf.Level.rv_mulVec, ← Formalism.L2.SG.Pf.Level.phi_star, ← map_inv₀,
    wCoord_rvsmul]
end Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
