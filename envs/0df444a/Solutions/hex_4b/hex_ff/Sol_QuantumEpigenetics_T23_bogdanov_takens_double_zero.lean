-- Prove2me | solution 1 for QuantumEpigenetics.T23_bogdanov_takens_double_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:04:05.330643+00:00
-- url     : https://prove2.me/submissions/93d0d76d-9daa-4c49-a7e2-3b844c57e26d


theorem solution (w : Int) :
    let g := 2 * w
    let m := w
    (2 * m - g = 0) ∧ (m * (m - g) + w * w = 0) := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
    | (unfold c4Num c4Den; grind)
    | (unfold c4Den; decide)
    | (simp only [c4Num, c4Den]; decide)
    | (simp only [f55Num, f55Den]; decide)
    | (unfold c4Den; omega)
    | (subst_vars; grind)
