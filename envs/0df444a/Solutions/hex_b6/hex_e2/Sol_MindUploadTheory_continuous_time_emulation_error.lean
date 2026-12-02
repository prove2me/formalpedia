-- Prove2me | solution 1 for MindUploadTheory.continuous_time_emulation_error
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:41:14.863895+00:00
-- url     : https://prove2.me/submissions/28bdf0ce-9964-4bb9-8c65-ea756e14fc27

import Mathlib.Analysis.ODE.Gronwall

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E → E) (K : NNReal) (hK : 0 < (K : ℝ)) (hv : ∀ t, LipschitzWith K (v t))
    (x y x' y' : ℝ → E) (a b δ ε : ℝ)
    (hx : ContinuousOn x (Set.Icc a b))
    (hx' : ∀ t ∈ Set.Ico a b, HasDerivWithinAt x (x' t) (Set.Ici t) t)
    (hxv : ∀ t ∈ Set.Ico a b, x' t = v t (x t))
    (hy : ContinuousOn y (Set.Icc a b))
    (hy' : ∀ t ∈ Set.Ico a b, HasDerivWithinAt y (y' t) (Set.Ici t) t)
    (hyv : ∀ t ∈ Set.Ico a b, dist (y' t) (v t (y t)) ≤ ε)
    (h0 : dist (x a) (y a) ≤ δ) :
    ∀ t ∈ Set.Icc a b, dist (x t) (y t) ≤
      δ * Real.exp (K * (t - a)) + ε / K * (Real.exp (K * (t - a)) - 1) := by
  intro t ht
  -- `x` is an exact solution, so its defect is `0`; `y` has defect at most `ε`.
  have hxb : ∀ s ∈ Set.Ico a b, dist (x' s) (v s (x s)) ≤ 0 := by
    intro s hs
    rw [hxv s hs, dist_self]
  have h := dist_le_of_approx_trajectories_ODE (εf := 0) (εg := ε) hv hx hx' hxb hy hy' hyv h0
    t ht
  -- Since `K ≠ 0`, Gronwall's bound is `δ e^{K(t-a)} + (ε/K)(e^{K(t-a)} - 1)`.
  rw [zero_add, gronwallBound, if_neg (ne_of_gt hK)] at h
  exact h
