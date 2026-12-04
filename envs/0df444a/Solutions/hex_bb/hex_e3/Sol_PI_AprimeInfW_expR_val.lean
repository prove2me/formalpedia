-- Prove2me | solution 1 for PI.AprimeInfW.expR_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:10.217143+00:00
-- url     : https://prove2.me/submissions/a3188934-9a58-4474-a310-ccbb8deb92b9

import Mathlib
import Definitions.hex_6d.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiSmoothHolds
import Definitions.hex_77.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfStd
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Theorems.hex_71.hex_b7.Thm_PI_AprimeInfW_inUJ_exp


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
open MeasureTheory Topology Metric Formalism.MainNotions.S Formalism.MainNotions.S.Gauge Matrix
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra
namespace PI.AprimeInfW
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))
    (hx : (unrealify x)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * unrealify x = 0) :
    (((expR ε x : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) =
      NormedSpace.exp (unrealify x) := by
  unfold expR
  rw [dif_pos (inUJ_exp ε _ hx)]
  rfl
end PI.AprimeInfW
