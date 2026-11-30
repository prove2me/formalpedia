-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_not_mem_Yo_iff_7caae0417cd3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:05:30.828995+00:00
-- url     : https://prove2.me/submissions/1d92f6d0-8806-4762-9223-c4bffe1a286d

import Mathlib
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Metric
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace DivisorNull
theorem _root_.solution {A : FinHolAtlas D X} (R : RegChartData A) (j : Fin R.n) {y : X}
    (hy : y ∈ (R.ψ j).source) (hW : R.ψ j y ∈ R.W j) :
    y ∉ R.Yo ↔ ∏ i ∈ R.S j, R.ψ j y i = 0 := by
  have h := R.mem_Yo_iff j _ hW
  rw [(R.ψ j).left_inv hy] at h
  rw [h, not_not, Finset.prod_eq_zero_iff]
  rfl
end DivisorNull
end GroundTheory.Heights₂.Heights.AnalyticLimit
