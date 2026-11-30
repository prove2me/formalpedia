-- Prove2me | solution 1 for PIW.MassDataColumns.inG_mul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:50:16.127235+00:00
-- url     : https://prove2.me/submissions/121392eb-1ea8-43cd-8495-3119f1b0f90d

import Definitions.hex_e9.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_FirstProjMkVecEqMulVec
import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt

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
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution {X : HidaSetting D} {p : TypX X} {a : FpX X p} (c : FpX X p)
    (hc : c ∈ p.1.adicCompletionIntegers X.B.I.F) (ha : InG X p a) : InG X p (c * a) := by
  obtain ⟨y, rfl⟩ := ha
  exact ⟨⟨c, hc⟩ * y, by push_cast; ring⟩
end PIW.MassDataColumns
