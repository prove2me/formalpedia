-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positive_right_derivative_strict_increment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:59:51.772767+00:00
-- url     : https://prove2.me/submissions/a0497a05-0a4a-4fc1-bc79-430a79b041c1

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (a s : ℝ) (hs : 0 < s)
    (hM : MonotoneOn W (Ici a)) (hD : HasDerivWithinAt W s (Ici a) a) :
    ∀ d : ℝ, 0 < d → W a < W (a+d) := by
  intro d hd
  have hLim := (hasDerivWithinAt_iff_tendsto_slope.mp hD)
  have hsSet : Ici a \ {a} = Ioi a := by
    ext z
    simp only [Set.mem_sdiff,mem_Ici,mem_singleton_iff,mem_Ioi,lt_iff_le_and_ne,ne_comm]
  rw [hsSet] at hLim
  have hP : ∀ᶠ z in 𝓝[>] a, 0 < slope W a z := (tendsto_order.mp hLim).1 0 hs
  have hN : ∀ᶠ z in 𝓝[>] a, z ∈ Ioo a (a+d) :=
    Ioo_mem_nhdsGT (lt_add_of_pos_right a hd)
  obtain ⟨z,hz,hPos⟩ := (hN.and hP).exists
  have hInc : W a < W z := by
    have hp : 0 < (z-a)⁻¹ := inv_pos.mpr (sub_pos.mpr hz.1)
    rw [slope,smul_eq_mul,vsub_eq_sub] at hPos
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hp).mp hPos)
  exact hInc.trans_le (hM (mem_Ici.mpr hz.1.le) (mem_Ici.mpr (le_add_of_nonneg_right hd.le)) hz.2.le)
