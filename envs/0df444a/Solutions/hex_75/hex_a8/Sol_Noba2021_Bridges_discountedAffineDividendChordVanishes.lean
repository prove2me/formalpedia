-- Prove2me | solution 1 for Noba2021.Bridges.discountedAffineDividendChordVanishes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:08:03.372838+00:00
-- url     : https://prove2.me/submissions/76179572-acbe-4a85-82dc-b84c73c689bf

import Theorems.hex_d3.hex_58.Thm_Noba2021_Bridges_upperDividendCellSlopeEventuallyOne
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (h : ∀ z≥a,w z=w a+(z-a))
    (y l r c : ℕ → ℝ) (hl : ∀ n, 0<l n)
    (hY : Tendsto y atTop (𝓝 b)) (hR : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => c n*(1-(w (y n+l n-r n)-w (y n-r n))/l n)) atTop (𝓝 0) := by
  have H := Noba2021.Bridges.upperDividendCellSlopeEventuallyOne w a b hab h y l r
    (fun n => (hl n).le) hY hR
  apply tendsto_const_nhds.congr'
  filter_upwards [H] with n hn
  change 0=c n*(1-(w (y n+l n-r n)-w (y n-r n))/l n)
  rw [hn,div_self (hl n).ne',sub_self,mul_zero]
