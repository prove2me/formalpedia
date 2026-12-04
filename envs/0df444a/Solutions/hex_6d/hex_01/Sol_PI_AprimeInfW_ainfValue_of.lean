-- Prove2me | solution 1 for PI.AprimeInfW.ainfValue_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:57.499499+00:00
-- url     : https://prove2.me/submissions/ae561506-329f-4388-a31c-e1e204f1ea9d

import Mathlib
import Definitions.hex_7a.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ClauseUnique
import Definitions.hex_8a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AinfValueOf
import Theorems.hex_b8.hex_90.Thm_PI_AprimeInfW_aVal_eq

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
namespace PI.AprimeInfW
theorem _root_.solution (hE : ExInf) (hP : PushInf) (hW : WeilInf) (hH : HtotInf) : AinfValue := by
  intro D X hb FdN FdN' u u' ψ hX hM hS hG hT
  obtain ⟨e1, e2, e3⟩ := hH X hb FdN FdN' u u' hX
  have ex := hE X hb FdN FdN' u u' ψ hX hM hS
  refine ⟨ex.1, fun μ hμ => ⟨(ex.2 μ hμ).1, fun ν hν => ⟨(ex.2 μ hμ).2 ν hν, fun fib hfib f hf s hs => ?_⟩⟩⟩
  rw [hW X hb FdN FdN' u u' hX f hf s hs, hP X hb FdN FdN' u u' ψ hX hM hS hG hT μ ν fib hμ hν hfib,
    lintegral_smul_measure, e1, aVal_eq]
  have ht : 0 < (X.muH u' Set.univ).toReal := ENNReal.toReal_pos e2.ne' e3.ne
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_toReal e3.ne, div_eq_mul_inv]
  ring
end PI.AprimeInfW
