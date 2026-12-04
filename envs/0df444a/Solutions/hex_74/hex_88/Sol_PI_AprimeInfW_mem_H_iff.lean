-- Prove2me | solution 1 for PI.AprimeInfW.mem_H_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:10:32.012886+00:00
-- url     : https://prove2.me/submissions/50831e00-42be-424a-93b7-e233f3e49a39

import Mathlib
import Definitions.hex_0b.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_HaarUniqInf
import Definitions.hex_35.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_OrbMSectMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word)
namespace PI.AprimeInfW
theorem _root_.solution (h : GI X) :
    h ∈ Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u') ↔
      h • ratTup (F := X.B.I.F) (Ainf X.B.I.F) (tupH (frameOf X u')) = ratTup (F := X.B.I.F) (Ainf X.B.I.F) (tupH (frameOf X u')) :=
  MulAction.mem_stabilizer_iff
end PI.AprimeInfW
