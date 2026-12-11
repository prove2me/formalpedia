-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm20_cayley_strict_contraction
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:14:07.254697+00:00
-- url     : https://prove2.me/submissions/e19c1953-2c91-4ded-a501-665dcd8e3508


theorem solution (A B : Int) (hB : 0 < B) :
    (2 - B) * (2 - B) + A * A < (2 + B) * (2 + B) + A * A := by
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
