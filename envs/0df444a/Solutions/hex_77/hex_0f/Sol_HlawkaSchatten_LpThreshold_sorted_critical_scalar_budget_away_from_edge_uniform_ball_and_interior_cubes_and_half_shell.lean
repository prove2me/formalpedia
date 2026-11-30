-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.sorted_critical_scalar_budget_away_from_edge_uniform_ball_and_interior_cubes_and_half_shell
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T11:31:58.270355+00:00
-- url     : https://prove2.me/submissions/14e07b15-2637-4958-81bf-877ccd00eac2

import Theorems.hex_e4.hex_9f.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell
import Theorems.hex_d8.hex_cb.Thm_HlawkaSchatten_LpThreshold_sorted_critical_scalar_budget_away_from_edge_uniform_ball_and_interior_cubes_and_half_shell_and_regular_zero_shell
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

open Set
set_option autoImplicit false

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    let U := fun θ : ℝ => {d : ℝ | 0<d ∧ d≤1/25 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 1/2-d≤v 0 → v 0≤1/2 →
        (∀ i : Fin 3, θ*(1-v 0)≤v i.succ) → B v}
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      1/4<w 0 → w 0<1/2 → 7/100<w 2+w 3 →
      (13/200 : ℝ)^2< (∑ i,(w i-1/4)^2) →
      ¬(∀ i,|w i-(![5/16, 3/10, 9/40, 13/80] : Fin 4 → ℝ) i|≤3/80) →
      ¬(∀ i,|w i-(![21/50, 11/50, 1/5, 4/25] : Fin 4 → ℝ) i|≤1/25) →
      w 0 < 1/2-sSup (U (w 3/(1-w 0)))/2 → B w := by
  intro B U w hsum hpos h32 h21 h10 hquarter hhalf hedge hball hcentral hhigher hShell
  let R := fun v : Fin 4 → ℝ =>
      1/10≤v 2/(1-v 3) ∧ v 0/(1-v 3)≤47/100
  let Z := {d : ℝ | 0<d ∧ d≤1/4 ∧ ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 0≤v 3 → v 3≤d →
        v 2≤v 1 → v 1≤v 0 → R v → B v}
  by_cases hNear : R w ∧ w 3≤sSup Z/2
  · obtain ⟨d,hd₀,hd₁,hd⟩ := HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell
    have hdZ : d∈Z := ⟨hd₀,hd₁,hd⟩
    have hBound : BddAbove Z := ⟨1/4,fun D hD => hD.2.1⟩
    have hWidth : 0<sSup Z := hd₀.trans_le (le_csSup hBound hdZ)
    obtain ⟨D,hD,hDD⟩ := exists_lt_of_lt_csSup ⟨d,hdZ⟩
      (by linarith only [hWidth] : sSup Z/2<sSup Z)
    exact hD.2.2 w hsum hpos.le (hNear.2.trans hDD.le) h21 h10 hNear.1
  · exact HlawkaSchatten.LpThreshold.sorted_critical_scalar_budget_away_from_edge_uniform_ball_and_interior_cubes_and_half_shell_and_regular_zero_shell w hsum hpos h32 h21 h10 hquarter hhalf hedge hball hcentral hhigher hShell hNear

#print axioms solution
