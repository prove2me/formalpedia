-- Prove2me | solution 1 for GaussProcSparsify.Optimal.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:54:21.894156+00:00
-- url     : https://prove2.me/submissions/b3239982-59b3-4aa6-8162-2b6265e058a0

import Mathlib
import Definitions.hex_c7.hex_ce.Def_GaussProcSparsify_Optimal_Softmax
import Theorems.hex_76.hex_cb.Thm_GaussProcSparsify_Optimal_Euler_endpoint_shift

open MeasureTheory
open GaussProcSparsify.Optimal

theorem solution {n : ℕ} (T : Finset (Vec n)) (hT : T.Nonempty)
    (ε : ℝ) (hε : 0 < ε) (S : Set (Vec n)) (proj : T → S)
    (hproj : ∀ t : T, ‖(t : Vec n) - (proj t : Vec n)‖ ≤ ε)
    (β : ℝ) (hβ : 0 < β) :
    ∃ a : T → ℝ → ℝ,
      (∀ t, AbsolutelyContinuousOnInterval (a t) 0 1) ∧
      (∀ t, a t 0 = 0) ∧
      (∀ t : T, (proj t : Vec n) = (t : Vec n) →
        ∀ θ ∈ Set.Icc (0 : ℝ) 1, a t θ = 0) ∧
      eLpNorm (fun g =>
        softmax β (fun (t : T) θ => (t : Vec n) - θ • ((t : Vec n) - (proj t : Vec n))) a 1 g -
        softmax β (fun (t : T) θ => (t : Vec n) - θ • ((t : Vec n) - (proj t : Vec n))) a 0 g)
        2 (gaussian n) ≤ ENNReal.ofReal ε := by
  have : Nonempty T := hT.to_subtype
  obtain ⟨b, hb0, hb⟩ := GaussProcSparsify.Optimal.Euler.endpoint_shift (ι := T)
    (fun i => (i : Vec n)) (fun i => (i : Vec n) - (proj i : Vec n)) ε hε hproj β hβ
  refine ⟨fun t θ => θ * b t, ?_, ?_, ?_, ?_⟩
  · intro t
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ‖b t‖₊)
    refine LipschitzWith.lipschitzOnWith ?_
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, coe_nnnorm, Real.norm_eq_abs]
    rw [← sub_mul, abs_mul, mul_comm]
  · intro t; simp
  · intro t ht θ _
    have : b t = 0 := hb0 t (by rw [ht]; simp)
    simp [this]
  · convert hb using 3 with g
    simp [softmax, GaussProcSparsify.Optimal.Euler.lse]
