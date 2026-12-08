-- Prove2me | solution 3 for PIW.MassDataColumns.vecV_incl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:09:30.440289+00:00
-- url     : https://prove2.me/submissions/df102a75-ced5-4a5a-a48f-c8e064b06c93

import Definitions.hex_20.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffCong
import Definitions.hex_fa.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}
theorem solution (X : HidaSetting D) (p : TypX X) (y : Fin X.B.I.n → X.B.I.E) :
    PI.FinKW.vecV X.B.I p.1 (Formalism.L2.SG.HidaSetting.incl X.B.I y) = ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold X.B.I.F; first | rfl | omega | ring | norm_num | simp_all | grind)
