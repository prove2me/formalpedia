-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_last_cell_terminal_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:23:32.885773+00:00
-- url     : https://prove2.me/submissions/e79c818e-1e91-4a57-a30a-0a68bec57c70

import Theorems.hex_f9.hex_c3.Thm_AvramDividend_Classical_avram_wave3_04_rightLimit_leftLimit_eq_dividend
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (x q : ℝ) (v : ℝ → ℝ) (hv : Continuous v)
    (w : Ω) (T : ℝ≥0) (hT : 0 < T) (a b : ℕ → ℝ≥0)
    (ha : Tendsto a atTop (𝓝[<] T))
    (hb : Tendsto b atTop (𝓝[Ici T] T)) :
    Tendsto (fun n => Real.exp (-q*(b n : ℝ)) *
      v (x+X.X (b n) w-rightLimit D (a n) w)) atTop
      (𝓝 (Real.exp (-q*(T : ℝ))*v (riskProcess X x D T w))) := by
  have hA := (avram_wave3_04_rightLimit_leftLimit_eq_dividend D hD w T hT).comp ha
  have hX := (X.rightCont w T).tendsto.comp hb
  have hR : Tendsto (fun n => x+X.X (b n) w-rightLimit D (a n) w) atTop
      (𝓝 (riskProcess X x D T w)) := (tendsto_const_nhds.add hX).sub hA
  have hc : Continuous (fun t : ℝ≥0 => -q*(t:ℝ)) := continuous_const.mul NNReal.continuous_coe
  have hB := (hc.continuousAt (x := T)).tendsto.comp (hb.mono_right nhdsWithin_le_nhds)
  exact (Real.continuous_exp.continuousAt.tendsto.comp hB).mul (hv.continuousAt.tendsto.comp hR)
