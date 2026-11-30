-- Prove2me | solution 1 for CompetingChains.Cournot.lemma_2a_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-10-20T09:20:56.135707+00:00
-- url     : https://prove2.me/submissions/56a7edef-aab0-4075-a854-9e63c3ebf746

-- Direction: Alexander Richard Towell (queelius); formalization: OpenAI Codex.
-- Mathematical model: Albert Y. Ha, Quan Tian and Shilu Tong (2017).
-- Platform formulation and prior qualifications: mikedeng1; review: Shuze Chen.
import Mathlib
import Definitions.hex_ff.hex_85.Def_CompetingChains_Cournot_Setting
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CompetingChains.Cournot
namespace ChainsResearch
lemma denoms (k γ u : ℝ) (hk : 1/3 < k) (hg0 : 0 ≤ γ) (hg1 : γ < 1) (hu : 0 < u) :
    0 < (4*u+4+γ*u)*k-(u+1) ∧
    0 < (8*(u+1)^2-γ^2*u^2)*k-2*(u+1)^2 ∧
    0 < 2*(u+1)+γ*u ∧ 0 < 4*k-1 ∧ 0 < (γ+4)*k-1 := by
  have hk0 : 0 < k := by linarith
  have hg : 0 ≤ γ*u := mul_nonneg hg0 (le_of_lt hu)
  have hgu : γ*u < u := by nlinarith
  have hq : γ^2*u^2 < u^2 := by nlinarith [mul_pos (sub_pos.mpr hgu) (show 0 < u+γ*u by linarith)]
  have hd : 0 < 8*(u+1)^2-γ^2*u^2 := by nlinarith [sq_nonneg (u+1)]
  have hp := mul_pos (show 0 < 3*k-1 by linarith) hd
  have hpk := mul_nonneg (le_of_lt hk0) hg
  have hpγ := mul_nonneg hg0 (le_of_lt hk0)
  refine ⟨?_, ?_, by positivity, by linarith, by nlinarith⟩
  · nlinarith [mul_pos (show 0 < 3*k-1 by linarith) (show 0 < u+1 by linarith)]
  · nlinarith [sq_nonneg u]

lemma coeff_bounds (k γ t σsq : ℝ) (hk : 1/3 < k) (hg0 : 0 ≤ γ)
    (hg1 : γ < 1) (ht : 0 < t) (hs : 0 < σsq) :
    ∀ Xi Xj, 0 < C k γ t σsq Xi Xj ∧ C k γ t σsq Xi Xj < 1 := by
  have hu : 0 < t*σsq := mul_pos ht hs
  obtain ⟨ha,hb,hc,hd,he⟩ := denoms k γ (t*σsq) hk hg0 hg1 hu
  have hk0 : 0 < k := by linarith
  have h3 : 0 < 3*k-1 := by linarith
  have hγ : 0 < 1-γ := by linarith
  have hpart := mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hk0) hg0) (sq_nonneg (t*σsq))) (le_of_lt hγ)
  intro Xi Xj
  cases Xi <;> cases Xj <;> simp only [C]
  · constructor
    · exact div_pos (mul_pos hk0 hu) ha
    · apply (div_lt_one ha).mpr
      nlinarith [mul_pos h3 (show 0 < t*σsq+1 by linarith), mul_nonneg (le_of_lt hk0) (mul_nonneg hg0 (le_of_lt hu))]
  · have hB : 0 < (8*(1+t*σsq)^2-γ^2*(t*σsq)^2)*k-2*(t*σsq+1)^2 := by simpa [add_comm] using hb
    constructor
    · apply div_pos _ hB
      have : 0 < 2-γ := by linarith
      positivity
    · apply (div_lt_one hB).mpr
      nlinarith [mul_pos h3 (sq_pos_of_pos (show 0 < t*σsq+1 by linarith)), mul_pos hk0 (show 0 < t*σsq+1 by linarith)]
  · constructor
    · apply div_pos _ hb
      apply mul_pos _ hu
      nlinarith [mul_pos h3 (show 0 < t*σsq+1 by linarith), mul_pos hk0 (show 0 < 1+(1-γ)*(t*σsq) by positivity)]
    · apply (div_lt_one hb).mpr
      nlinarith [mul_pos hd (mul_pos (show 0 < t*σsq+1 by linarith) (show 0 < t*σsq+2 by linarith))]
  · constructor
    · exact div_pos hu hc
    · apply (div_lt_one hc).mpr
      nlinarith [mul_nonneg hg0 (le_of_lt hu)]
end ChainsResearch


theorem solution (a c k γ t σsq : ℝ) (hk : 1 / 3 < k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ht : 0 < t) (hσ : 0 < σsq) :
    ∀ (Xi Xj : Arrangement) (y : ℝ),
      qbar a c k γ + C k γ t σsq Xi Xj * y =
        br a c k γ Xi (sig t σsq * y)
          (qbar a c k γ + C k γ t σsq Xj Xi * (sig t σsq * y)) (qbar a c k γ) := by
  have hu := mul_pos ht hσ
  obtain ⟨ha,hb,hc,hd,he⟩ := ChainsResearch.denoms k γ (t*σsq) hk hγ0 hγ1 hu
  have hb' : (8*(1+t*σsq)^2-γ^2*(t*σsq)^2)*k-2*(t*σsq+1)^2 ≠ 0 := by
    simpa [add_comm] using hb.ne'
  have hu' : 1+t*σsq ≠ 0 := by positivity
  intro Xi Xj y
  cases Xi <;> cases Xj <;> simp only [C, qbar, br, sig] <;>
    field_simp (disch := first | assumption | positivity | nlinarith) <;> ring
