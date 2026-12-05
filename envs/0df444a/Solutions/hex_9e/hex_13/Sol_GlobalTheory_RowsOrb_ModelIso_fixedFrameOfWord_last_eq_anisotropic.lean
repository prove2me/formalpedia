-- Prove2me | solution 1 for GlobalTheory.RowsOrb.ModelIso.fixedFrameOfWord_last_eq_anisotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:52:13.923405+00:00
-- url     : https://prove2.me/submissions/efae8e73-8738-4852-a2b0-2d003668fcbd

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_33.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalIsometricDefiniteModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.ModelIso
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace GlobalTheory.RowsOrb.ModelIso
theorem _root_.solution : (GlobalTheory.TypeAsm.F0 X u).e (Fin.last _) = X.zu u := by
  show (lf D (X.Fu u)).fl.fvec (Fin.last _) = X.zu u
  rw [GlobalTheory.TypeAsm.fv_last]
  exact X.flagZVector u
end GlobalTheory.RowsOrb.ModelIso
