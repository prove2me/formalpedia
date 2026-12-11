-- Prove2me | solution 1 for QuantumEpigenetics.T33_mitotic_saddle_node_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:03:56.201328+00:00
-- url     : https://prove2.me/submissions/13cca1cc-b9c9-4996-8abc-16f001029a5c


theorem solution (d q : Int) :
    let D := d * (2 - q)
    let p_num := d - q
    let p0_num := (1 - q) * (d - q) + q * (2 - q)
    p_num + p0_num = D := by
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
