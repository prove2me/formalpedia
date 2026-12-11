-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm08_n2_multiplicative_super_stam
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:14:14.31294+00:00
-- url     : https://prove2.me/submissions/b4c1ecb5-3b6d-4ad6-a3f9-7e01ebbe2b4d


theorem solution (X Y : Int) :
    2 * (X + Y + X * Y) = 2 * X + 2 * Y + 2 * (X * Y) := by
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
    | (intros; grind)
    | grind
    | (intros; simp only []; grind)
    | (intro p q disc lam; subst_vars; grind)
    | (simp only []; decide)
