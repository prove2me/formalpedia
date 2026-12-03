-- Prove2me | solution 1 for PI.IwaMeasEx.Gauge.ZetaZeros.trotter_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:36:35.321036+00:00
-- url     : https://prove2.me/submissions/d6cf410f-fe46-4703-a7ca-5a9fda9ab39a

import Definitions.hex_7e.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RiemHaarOfSteps
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Theorems.hex_ec.hex_72.Thm_PI_IwaMeasEx_Gauge_ZetaZeros_trotter_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Gauge PI.IwaMeasEx.Gauge.ZetaZeros
open Filter Topology Formalism.MainNotions.S
namespace PI.IwaMeasEx.Gauge.ZetaZeros
theorem _root_.solution {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun k : ℕ => (NormedSpace.exp ((k : ℝ)⁻¹ • A) * NormedSpace.exp ((k : ℝ)⁻¹ • B)) ^ k) atTop
      (𝓝 (NormedSpace.exp (A + B))) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => trotter_entry A B i j
end PI.IwaMeasEx.Gauge.ZetaZeros
