-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_zero_cap_ruin_clock_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:50:06.759533+00:00
-- url     : https://prove2.me/submissions/fd8983f4-062a-4dac-87b6-dbe00aea12e7

import Mathlib.Topology.Order.MonotoneConvergence
import Theorems.hex_d4.hex_e0.Thm_LoeffenRenaud2010_Bridges_actual_zero_cap_reserve_approximation
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (w : Ω) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hlim : Tendsto b atTop (𝓝 0)) (hmon : Antitone b) :
    Tendsto (fun n => ruinTime X 0 (barrierStrategy X 0 (b n)) w) atTop
      (𝓝 (ruinTime X 0 (barrierStrategy X 0 0) w)) := by
  let R (n : ℕ) := ruinTime X 0 (barrierStrategy X 0 (b n)) w
  let R₀ := ruinTime X 0 (barrierStrategy X 0 0) w
  have hi : (⨅ n, R n) = R₀ := by
    apply le_antisymm
    · change (⨅ n, R n) ≤ R₀
      unfold R₀ ruinTime
      refine le_iInf fun t => le_iInf fun ht => ?_
      have he : ∀ᶠ n in atTop, b n < -riskProcess X 0 (barrierStrategy X 0 0) t w :=
        hlim (Iio_mem_nhds (show 0 < -riskProcess X 0 (barrierStrategy X 0 0) t w by linarith))
      obtain ⟨n,hn⟩ := he.exists
      have hp : riskProcess X 0 (barrierStrategy X 0 (b n)) t w < 0 := by
        have H := (LoeffenRenaud2010.Bridges.actual_zero_cap_reserve_approximation X (b n) (hb n) w t).2
        have H' : b n < -riskProcess X 0 (barrierStrategy X 0 0) t w := hn
        linarith
      exact (iInf_le _ n).trans ((iInf_le _ t).trans (iInf_le _ hp))
    · change R₀ ≤ ⨅ n, R n
      refine le_iInf fun n => ?_
      unfold R ruinTime
      refine le_iInf fun t => le_iInf fun ht => ?_
      have hp : riskProcess X 0 (barrierStrategy X 0 0) t w < 0 :=
        lt_of_le_of_lt (LoeffenRenaud2010.Bridges.actual_zero_cap_reserve_approximation X (b n) (hb n) w t).1 ht
      exact (iInf_le _ t).trans (iInf_le _ hp)
  have ha : Antitone R := by
    intro n m hnm
    change ruinTime X 0 (barrierStrategy X 0 (b m)) w ≤
      ruinTime X 0 (barrierStrategy X 0 (b n)) w
    unfold ruinTime
    refine le_iInf fun t => le_iInf fun ht => ?_
    have H : barrierStrategy X 0 (b n) t w ≤ barrierStrategy X 0 (b m) t w := by
      unfold barrierStrategy
      split_ifs
      · exact le_rfl
      · exact max_le_max le_rfl (add_le_add_left (sub_le_sub_left (hmon hnm) 0) _)
    have h : riskProcess X 0 (barrierStrategy X 0 (b m)) t w < 0 :=
      lt_of_le_of_lt (sub_le_sub_left H _) ht
    exact (iInf_le _ t).trans (iInf_le _ h)
  simpa only [hi] using tendsto_atTop_iInf ha
