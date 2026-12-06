-- Prove2me | solution 2 for PI.AprimeInfW.MuB.sqrt_matI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:38:28.710315+00:00
-- url     : https://prove2.me/submissions/04b74ed6-4865-4b69-8fe0-867cc2180d48

import Mathlib
import Definitions.hex_46.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MuBridgeA
import Definitions.hex_14.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_LamCut
import Definitions.hex_25.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MatNDHHolds
import Definitions.hex_8c.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MuBridgeB
import Theorems.hex_16.hex_27.Thm_PI_AprimeInfW_MuB_det_matI
import Theorems.hex_c3.hex_60.Thm_PI_AprimeInfW_MuB_abs_prod_qD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW PI.AprimeInfW.MuB
open MeasureTheory Topology Filter Metric NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal Formalism.MainNotions.S Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix ComplexConjugate
open Classical
variable {D : D7} (X : HidaSetting D)
namespace PI.AprimeInfW.MuB
theorem _root_.solution (hd : (matI X).det ≠ 0) :
    (Bq X).det ≠ 0 ∧ Real.sqrt |(matI X).det| =
      |(Bq X).det| * 2 ^ (X.B.I.n * (D.R.rS + 1 + D.R.rS) * Fintype.card (InfinitePlace X.B.I.F)) := by
  have hdm := det_matI X
  refine ⟨fun h0 => hd (by rw [hdm, h0]; ring), ?_⟩
  rw [hdm, abs_mul, abs_prod_qD, abs_pow, sq_abs]
  have hnn : 0 ≤ |(Bq X).det| * (2 : ℝ) ^ (X.B.I.n * (D.R.rS + 1 + D.R.rS) * Fintype.card (InfinitePlace X.B.I.F)) :=
    mul_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _)
  rw [← Real.sqrt_sq hnn, mul_pow, sq_abs]
end PI.AprimeInfW.MuB
