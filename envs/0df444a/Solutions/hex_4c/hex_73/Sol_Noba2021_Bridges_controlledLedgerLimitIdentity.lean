-- Prove2me | solution 1 for Noba2021.Bridges.controlledLedgerLimitIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:37:03.856915+00:00
-- url     : https://prove2.me/submissions/9d0f99b3-826b-4e7d-8e76-bee58ee6f1c6

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (A Z β : ℝ) (L R J C E : ℕ → ℝ)
    (l r j c : ℝ)
    (hL : Tendsto L atTop (𝓝 l)) (hR : Tendsto R atTop (𝓝 r))
    (hJ : Tendsto J atTop (𝓝 j)) (hC : Tendsto C atTop (𝓝 c))
    (hE : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |Z-A+L n-β*R n-J n-C n|≤E n) :
    Z-A+l-β*r=j+c := by
  let f (n : ℕ) := Z-A+L n-β*R n-J n-C n
  have hAbs : Tendsto (fun n => |f n|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg (f n))) h hE
  have hf : Tendsto f atTop (𝓝 (Z-A+l-β*r-j-c)) :=
    ((((hL.const_add (Z-A)).sub (hR.const_mul β)).sub hJ).sub hC)
  have he := tendsto_nhds_unique hf.abs hAbs
  have hz := abs_eq_zero.mp he
  linarith
