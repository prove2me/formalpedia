-- Prove2me | solution 1 for QuantumAllostery.T15_allK_ceiling_strictly_below_two
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:14:31.397731+00:00
-- url     : https://prove2.me/submissions/5f8d9ced-fa4b-454d-9315-d3fec8c729c9


theorem solution (s : Int) (_hs : 0 < s) :
    2 * s < 2 * (s + 1) ∧ (2 * 2 : Int) * 3 = 4 * (2 + 1) := by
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
