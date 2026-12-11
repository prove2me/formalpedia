-- Prove2me | solution 1 for QuantumAllostery.T21_goldilocks_K2_beats_K1_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:56.736548+00:00
-- url     : https://prove2.me/submissions/266a43ff-6f0c-4405-a60a-fe3be3bcb061


theorem solution :
    (32 : Int) < 36 := by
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
