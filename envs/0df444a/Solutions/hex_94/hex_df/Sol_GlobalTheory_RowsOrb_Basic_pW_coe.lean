-- Prove2me | solution 1 for GlobalTheory.RowsOrb.Basic.pW_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:50:23.49591+00:00
-- url     : https://prove2.me/submissions/2e44ade7-c04e-4507-a12f-3456a4728ac4

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisBis
import Definitions.hex_3e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitLatticeUnimodularAndPrimitive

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
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Basic
variable {D : D7}
variable (X : HidaSetting D)
namespace GlobalTheory.RowsOrb.Basic
theorem _root_.solution (v : (VS D).V) : ((pW X v : Wb X) : (VS D).V) = pr X v := rfl
end GlobalTheory.RowsOrb.Basic
