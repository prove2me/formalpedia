-- Prove2me | solution 2 for HlawkaSchatten.DiagonalConstruction.campaign_cutoff2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T21:55:01.112328+00:00
-- url     : https://prove2.me/submissions/db2a8b21-4ed8-43e0-9fd2-23f023f373c1

import Theorems.hex_37.hex_fb.Thm_HlawkaSchatten_Threshold_uniform_scalar_budget_to_048
import Theorems.hex_de.hex_ce.Thm_HlawkaSchatten_Threshold_uniform_scalar_budget_048_to_0495
import Definitions.hex_59.hex_a4.Def_HlawkaCombinedHalf
import Definitions.hex_5c.hex_0c.Def_HlawkaCombinedHighFrame
import Definitions.hex_29.hex_1d.Def_HlawkaWideJensen
import Definitions.hex_86.hex_ec.Def_HlawkaCombinedJensen
import Theorems.hex_cd.hex_93.Thm_HlawkaSchatten_DiagonalCutoff4_failure_has_collision_or_large_total
import Theorems.hex_9e.hex_0c.Thm_HlawkaSchatten_LpThreshold_hlawka_holds_below
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_30.hex_c7.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_275

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

open scoped NNReal
open Set HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

private theorem activation_cyclicConstant_eq_one
    (ordinary : HasHlawkaConstant (lpNorm criticalP : (Fin 3 → ℝ) → ℝ) 1) : cyclicConstant criticalP = 1 := by
  have hp := critical_holder_conjugate.lt
  have hp₀ := zero_lt_one.trans hp
  apply le_antisymm _ (one_le_cyclicConstant hp)
  unfold cyclicConstant
  refine csSup_le ⟨_,1,⟨by norm_num,by norm_num⟩,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  have t₀ : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 1/2).trans ht.1
  have bound := ordinary (cyclicX t) (cyclicY t) (cyclicZ t)
  change tripleGap (lpNorm criticalP) (cyclicX t) (cyclicY t) (cyclicZ t) ≤
    1*pairGapSum (lpNorm criticalP) (cyclicX t) (cyclicY t) (cyclicZ t) at bound
  rw [cyclic_tripleGap hp₀ t₀,cyclic_pairGapSum t₀] at bound
  rw [cyclicRatio]
  exact (div_le_iff₀ (cyclic_denominator_pos hp t₀)).2 bound

end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option Elab.async false

private theorem uniform_scalar_budget_to_0495 {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (low : 29/100 ≤ w 0) (cap : w 0 ≤ 99/200)
    (floor : (1-2*w 0)/6 ≤ w 3)
    (pair : w 0+w 1 ≤ 233/250)
    (spread : 8/25 ≤ w 0 ∨ w 3 ≤ 3/20 ∨ 31/50 ≤ w 0+w 1) :
    ScalarBudget q w 1 := by
  rcases le_total (w 0) (12/25) with inner | outer
  · exact HlawkaSchatten.Threshold.uniform_scalar_budget_to_048 band w order total low inner floor spread
  · exact HlawkaSchatten.Threshold.uniform_scalar_budget_048_to_0495 band w order total outer cap floor pair

theorem sharp_critical_to_275
    (ordinary : HasHlawkaConstant (lpNorm criticalP : (Fin 3 → ℝ) → ℝ) 1) :
    ∀ p ∈ Set.Icc criticalP (11/4),
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp
  obtain ⟨ha,hb⟩ := hp
  rcases ha.eq_or_lt with eq | above
  · subst p
    rw [show cyclicConstant criticalP = 1 from activation_cyclicConstant_eq_one ordinary]
    exact ordinary
  have peak {κ : ℝ} {P : PairSignMatrix} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
      (state : GlobalPairFailure p (cyclicConstant p) κ P)
      (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s) :
      lpNorm p (pairOrbitTotal P) ≤ 8/17 * (∑ i, lpNorm p (pairOrbitRow P i)) := by
    obtain ⟨σ,mass,order,total,_,head,pos,half,pos3,floor⟩ :=
      sorted_combined_bounds ha hb ordinary state chart
    let w := endpointNormalizedFourWeights p P ∘ σ
    obtain ⟨pair,better,_⟩ := combined_high_frame ha hb state.negative σ mass w rfl order total pos3 half
    by_contra! big
    have low : 8/25 ≤ w 0 := by
      unfold w
      rw [head,le_div_iff₀ pos]
      linarith only [big]
    rcases le_total (w 0) (99/200) with first | large
    · apply combined_budget_exclusion ha state.negative σ mass w rfl order half
      exact uniform_scalar_budget_to_0495 (combined_exponent_bounds ha hb) w order total
        (by linarith only [low]) first floor.le pair.le (Or.inl low)
    rcases le_total (w 3) (1/100) with thin | thick
    · have minP := ordinaryAnchor27095_lt_activation.trans_le ha
      exact Interval271.wide_jensen_exclusion (by linarith only [minP]) hb state.negative σ mass w rfl
        order total pos3 half large thin (better large)
    apply combined_budget_exclusion ha state.negative σ mass w rfl order half
    exact combined_half_budget (combined_exponent_bounds ha hb) w order total large half
      (by linarith only [large,better large]) thick
  by_contra fail
  obtain ⟨κ,P,o,s,state,chart,shared|large⟩ :=
    HlawkaSchatten.DiagonalCutoff4.failure_has_collision_or_large_total above (by linarith only [hb]) fail
  · obtain ⟨i,k,ne,eq⟩ := shared
    have limit := peak state chart
    obtain ⟨σ,mass,order,total,top,head,pos,_,_,floor⟩ :=
      sorted_combined_bounds ha hb ordinary state chart
    have early : 677/250 ≤ p := by linarith only [ordinaryAnchor27095_lt_activation.trans_le ha]
    let w := endpointNormalizedFourWeights p P ∘ σ
    have h10 : w 1 ≤ w 0 := order (by decide)
    have h21 : w 2 ≤ w 1 := order (by decide)
    have h32 : w 3 ≤ w 2 := order (by decide)
    have sum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using total
    have cap : w 0 ≤ 8/25 := by
      unfold w
      rw [head,div_le_iff₀ pos]
      linarith only [limit]
    rcases le_total (w 0) (29/100) with tiny | away
    · have pair : w 0+w 1 ≤ 29/100 + 29/100 := by linarith only [tiny,h10]
      have min : 13/100 ≤ w 3 := by linarith only [tiny,h10,h21,sum]
      exact ordered_collision_271_excluded_of_majorant early (by linarith only [hb])
        state chart ne eq σ order total top dominant271CoverPeak290 tiny pair min
    have useBudget (spread : w 3 ≤ 3/20 ∨ 31/50 ≤ w 0+w 1) : False := by
      apply combined_budget_exclusion ha state.negative σ mass w rfl order (by linarith only [cap])
      exact uniform_scalar_budget_to_0495 (combined_exponent_bounds ha hb) w order total
        away (by linarith only [cap]) floor.le (by linarith only [cap,h10]) (Or.inr spread)
    rcases le_total (w 3) (3/20) with thin | thick
    · exact useBudget (Or.inl thin)
    rcases le_total (w 0+w 1) (8/25+3/10) with short | tall
    · exact ordered_collision_271_excluded_of_majorant early (by linarith only [hb])
        state chart ne eq σ order total top dominant271CoverCumulative62 cap short thick
    · exact useBudget (Or.inr (by linarith only [tall]))
  · exact (not_lt_of_ge (peak state chart)) large

theorem sharp_two_to_275
    (ordinary : ∀ p ∈ Set.Icc (2 : ℝ) criticalP,
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) 1) :
    ∀ p ∈ Set.Icc (2 : ℝ) (11/4),
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp
  rcases le_total p criticalP with lower | upper
  · have h := ordinary p ⟨hp.1,lower⟩
    intro x y z
    have hp' : 1 < p := by linarith only [hp.1]
    apply (h x y z).trans
    apply mul_le_mul_of_nonneg_right (one_le_cyclicConstant hp')
    unfold pairGapSum pairGap
    linarith only [lpNorm_add hp'.le x y,lpNorm_add hp'.le x z,lpNorm_add hp'.le y z]
  · exact sharp_critical_to_275 (ordinary criticalP
      ⟨by exact (by norm_num : (2:ℝ) ≤ 5419/2000).trans ordinaryAnchor27095_lt_activation.le,le_rfl⟩) p ⟨upper,hp.2⟩

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, 2 ≤ p →
      IsLeast {C : ℝ | ∀ n : ℕ,
        HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
        (cyclicConstant p) := by
  intro p hp
  rcases le_total (11/4) p with high | low
  · exact HlawkaSchatten.DiagonalCutoff4.cutoff_275 p high
  apply HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p (by linarith only [hp])
  exact HlawkaSchatten.MiddlePrimal.sharp_two_to_275
    (fun r hr => HlawkaSchatten.LpThreshold.hlawka_holds_below r hr.1 hr.2 3) p ⟨hp,low⟩

#print axioms solution
