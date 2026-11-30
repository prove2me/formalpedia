-- Prove2me | solution 1 for PositivityTheory.CompleteLocalMinorRing.Minor.dvd_iff_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:13:30.314088+00:00
-- url     : https://prove2.me/submissions/3c0170bb-c1ac-4d37-8b6d-7155d20221a6

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.CompleteLocalMinorRing PositivityTheory.CompleteLocalMinorRing.Minor
open PowerSeries GlobalTheory.BK Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
omit [IsUltrametricDist K]
namespace PositivityTheory.CompleteLocalMinorRing.Minor
theorem _root_.solution {x y : O} (hy : algebraMap O K y ≠ 0) :
    y ∣ x ↔ ‖algebraMap O K x‖ ≤ ‖algebraMap O K y‖ := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_algebraMap_le c)
  · intro h
    obtain ⟨c, hc⟩ := (IsUnitBall.mem_range_iff (O := O)
      (algebraMap O K x / algebraMap O K y)).2 (by
        rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))
    refine ⟨c, IsUnitBall.inj (O := O) (K := K) ?_⟩
    rw [map_mul, hc, mul_div_cancel₀ _ hy]
end PositivityTheory.CompleteLocalMinorRing.Minor
