-- Prove2me | solution 1 for QuantumAllostery.T14_allK_ramanujan_ceiling_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:14:32.650022+00:00
-- url     : https://prove2.me/submissions/ab86e527-2976-42dc-9227-ae24249895cd


theorem solution (s : Int) :
    (s + 1) * (s + 1) + (s * s - 1) = 2 * s * (s + 1) := by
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
