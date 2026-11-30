-- Prove2me | solution 1 for Hadamard.OrderOne.mem_divisor_support_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:58:56.042276+00:00
-- url     : https://prove2.me/submissions/06739baf-4a5a-45e9-a6ed-bda8be1c666b

import Mathlib.Data.Set.Card
import Mathlib.Analysis.Analytic.Order
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
import Definitions.hex_9f.hex_16.Def_Hadamard_ZeroSet
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open scoped BigOperators
open Hadamard
open Complex Real Filter Metric MeromorphicOn
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R : ℝ} {u : ℂ}
    (hu_mem : u ∈ closedBall (0 : ℂ) |R|)
    (hf0 : f 0 ≠ 0) (hu0 : f u = 0) :
    u ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|)).support := by
  -- Compute the divisor value at `u` via the meromorphic order.
  have hmer : MeromorphicOn f (closedBall (0 : ℂ) |R|) := fun z _ =>
    (hf.analyticAt z).meromorphicAt
  have han : AnalyticAt ℂ f u := hf.analyticAt u
  -- Use preconnectedness of the closed ball to rule out infinite order.
  have hf_an : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |R|) := by
    intro z _
    exact hf.analyticAt z
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) |R| := by
    simp [Metric.mem_closedBall, abs_nonneg R]
  have horder0 : analyticOrderAt f 0 = 0 :=
    (hf.analyticAt 0).analyticOrderAt_eq_zero.2 hf0
  have horder0_ne_top : analyticOrderAt f 0 ≠ ⊤ := by
    simp [horder0]
  have hpre : IsPreconnected (closedBall (0 : ℂ) |R|) :=
    (convex_closedBall (0 : ℂ) |R|).isPreconnected
  have horder_ne_top : analyticOrderAt f u ≠ ⊤ :=
    hf_an.analyticOrderAt_ne_top_of_isPreconnected hpre h0_mem hu_mem horder0_ne_top
  have hdiv :
      MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u = (meromorphicOrderAt f u).untop₀ :=
    MeromorphicOn.divisor_apply hmer hu_mem
  have hmerOrder : meromorphicOrderAt f u = (analyticOrderAt f u).map (↑) :=
    han.meromorphicOrderAt_eq
  have horder_ne0 : analyticOrderAt f u ≠ 0 := (han.analyticOrderAt_ne_zero).2 hu0
  -- Show the divisor value is nonzero.
  -- Show the divisor value is nonzero.
  have hdiv_ne : MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u ≠ 0 := by
    cases hAU : analyticOrderAt f u with
    | top =>
        cases (horder_ne_top (by simp [hAU]))
    | coe n =>
        have hn_ne0 : n ≠ 0 := by
          intro hn0
          apply horder_ne0
          simp [hAU, hn0]
        have : MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u = (n : ℤ) := by
          simp [hdiv, hmerOrder, hAU]
        simp [this, hn_ne0]
  have : u ∈ Function.support (fun x : ℂ => MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) x) :=
    Function.mem_support.2 hdiv_ne
  simpa [Function.locallyFinsuppWithin.support] using this
end Hadamard.OrderOne
