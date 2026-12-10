-- Prove2me | solution 1 for BiasedGraphLorentzianWall.unitary_scaling_sharp_boundary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:01:09.903942+00:00
-- url     : https://prove2.me/submissions/b01edead-b948-4e02-8366-fac4f2bfc882

theorem solution (r l d : Int) (hr : r ≥ 2) :
    (2 * r * l - 2 * r * d = 2 * r * (l - d)) ∧
    (1 + 2 * r = 2 * r + 1) ∧
    (l > d → 2 * r * (l - d) > 0) := by
  refine ⟨?_, ?_, ?_⟩
  · grind
  · omega
  · intro hgt
    have h1 : 2 * r > 0 := by omega
    have h2 : l - d > 0 := by omega
    exact Int.mul_pos h1 h2
