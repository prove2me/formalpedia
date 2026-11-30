-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_diag_mul__bb4cf23eb833
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:08:53.821293+00:00
-- url     : https://prove2.me/submissions/955d7bd6-150f-4b4e-9cec-5bccde01cc6f

import Definitions.hex_24.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqZeroOfInPOfNoncompactRankZero
import Definitions.hex_d1.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_LieExponentialMajorantHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
theorem _root_.solution (a b : Fin n → ℝ) :
    diagonal (fun i => (a i : ℂ)) * diagonal (fun i => (b i : ℂ)) =
      diagonal (fun i => ((a i * b i : ℝ) : ℂ)) := by
  rw [diagonal_mul_diagonal]; congr 1; funext i; push_cast; rfl
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
