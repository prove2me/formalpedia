-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm07_n2_unitary_super_stam
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:14:15.317602+00:00
-- url     : https://prove2.me/submissions/b35baa01-1b0a-4af6-bb5c-2e9f0e2390da


theorem solution (D cA cB : Int) :
    2 * (D * D - cA * cB)
    = 2 * cB * (D - cA) + 2 * cA * (D - cB) + 2 * (D - cA) * (D - cB) := by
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
