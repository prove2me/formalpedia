-- Prove2me | solution 1 for QuantumAllostery.T09_K1_ceiling_rationalization
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:14:38.970603+00:00
-- url     : https://prove2.me/submissions/b6260828-401e-4c92-9323-766187e5381b


theorem solution :
    (3 * 3 - 4 * 2 : Int) = 1 ∧
    -- Exact rational bracket: 4 - 2*sqrt(2) in (11715/10000, 11716/10000)
    -- <=> 2*sqrt(2) in (28284/10000, 28285/10000) <=> 8 in (2.8284^2, 2.8285^2)
    (28284 * 28284 : Int) < 8 * 10000 * 10000 ∧
    (8 * 10000 * 10000 : Int) < (28285 * 28285 : Int) := by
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
