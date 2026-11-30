-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.sorted_critical_scalar_budget_away_from_edge_uniform_ball_and_interior_cubes
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T11:00:55.55512+00:00
-- url     : https://prove2.me/submissions/444e0adc-4282-44be-9a23-03c2d50b5207

import Theorems.hex_17.hex_e5.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_half_weight_shell
import Theorems.hex_77.hex_0f.Thm_HlawkaSchatten_LpThreshold_sorted_critical_scalar_budget_away_from_edge_uniform_ball_and_interior_cubes_and_half_shell
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

open Set
open scoped BigOperators NNReal Topology
set_option autoImplicit false

theorem solution :
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      1/4<w 0 → w 0<1/2 → 7/100<w 2+w 3 →
      (13/200 : ℝ)^2< (∑ i,(w i-1/4)^2) →
      ¬(∀ i,|w i-(![5/16, 3/10, 9/40, 13/80] : Fin 4 → ℝ) i|≤3/80) →
      ¬(∀ i,|w i-(![21/50, 11/50, 1/5, 4/25] : Fin 4 → ℝ) i|≤1/25) →
      ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
        ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
          (∑ i,w i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
            (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2) := by
  intro w hsum hpos h32 h21 h10 hquarter hhalf hedge hball hcentral hhigher
  let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
  let U := fun θ : ℝ => {d : ℝ | 0<d ∧ d≤1/25 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 1/2-d≤v 0 → v 0≤1/2 →
        (∀ i : Fin 3, θ*(1-v 0)≤v i.succ) → B v}
  let θ := w 3/(1-w 0)
  have h1 : 0<1-w 0 := by linarith only [hhalf]
  have hθ : 0<θ := div_pos hpos h1
  by_cases hNear : 1/2-sSup (U θ)/2≤w 0
  · obtain ⟨d,hd₀,hd₁,hd⟩ := HlawkaSchatten.LpThreshold.positive_width_critical_half_weight_shell θ hθ
    have hdU : d∈U θ := ⟨hd₀,hd₁,hd⟩
    have hBound : BddAbove (U θ) := ⟨1/25,fun z hz => hz.2.1⟩
    have hWidth : 0<sSup (U θ) := hd₀.trans_le (le_csSup hBound hdU)
    obtain ⟨D,hD,hDD⟩ := exists_lt_of_lt_csSup ⟨d,hdU⟩
      (by linarith only [hWidth] : sSup (U θ)/2<sSup (U θ))
    have hSmall (i : Fin 3) : θ*(1-w 0)≤w i.succ := by
      dsimp [θ]
      rw [div_mul_cancel₀ _ h1.ne']
      fin_cases i
      · exact h32.trans h21
      · exact h32
      · exact le_rfl
    exact hD.2.2 w hsum (by linarith only [hDD,hNear]) hhalf.le hSmall
  · exact HlawkaSchatten.LpThreshold.sorted_critical_scalar_budget_away_from_edge_uniform_ball_and_interior_cubes_and_half_shell w hsum hpos h32 h21 h10 hquarter hhalf hedge hball hcentral hhigher
      (lt_of_not_ge hNear)

#print axioms solution
