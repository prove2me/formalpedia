-- Prove2me | solution 1 for PositivityTheory.CompleteLocalMinorRing.Minor.isAdicComplete_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:47:37.821197+00:00
-- url     : https://prove2.me/submissions/b8ef8741-06c8-4b48-aff1-d985167a5e5f

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
import Theorems.hex_86.hex_51.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_dvd_iff_norm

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
theorem _root_.solution [CompleteSpace K] {c : O} (h0 : algebraMap O K c ≠ 0)
    (h1 : ‖algebraMap O K c‖ < 1) : IsAdicComplete (Ideal.span {c}) O := by
  have hmem : ∀ (n : ℕ) (x : O), x ∈ (Ideal.span {c} ^ n • ⊤ : Submodule O O) ↔
      ‖algebraMap O K x‖ ≤ ‖algebraMap O K c‖ ^ n := by
    intro n x
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      dvd_iff_norm (K := K) (by rw [map_pow]; exact pow_ne_zero _ h0), map_pow, norm_pow]
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (algebraMap O K c)) h1
  have : IsHausdorff (Ideal.span {c}) O := ⟨fun x hx => by
    apply IsUnitBall.inj (O := O) (K := K)
    rw [map_zero, ← norm_le_zero_iff]
    refine ge_of_tendsto' hlim fun n => ?_
    have := hx n
    rwa [SModEq.zero, hmem] at this⟩
  have : IsPrecomplete (Ideal.span {c}) O := ⟨fun f hf => by
    have hd : ∀ m n, m ≤ n → ‖algebraMap O K (f m) - algebraMap O K (f n)‖ ≤
        ‖algebraMap O K c‖ ^ m := fun m n h => by
      have := hf h
      rwa [SModEq.sub_mem, hmem, map_sub] at this
    have hc : CauchySeq fun n => algebraMap O K (f n) :=
      cauchySeq_of_le_tendsto_0' _ (fun m n h => by rw [dist_eq_norm]; exact hd m n h) hlim
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    obtain ⟨L, hL⟩ := (IsUnitBall.mem_range_iff (O := O) y).2
      (le_of_tendsto' hy.norm fun n => norm_algebraMap_le _)
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.sub_mem, hmem, map_sub, hL]
    refine le_of_tendsto (hy.const_sub (algebraMap O K (f n))).norm ?_
    exact eventually_atTop.2 ⟨n, fun m hm => hd n m hm⟩⟩
  exact {}
end PositivityTheory.CompleteLocalMinorRing.Minor
