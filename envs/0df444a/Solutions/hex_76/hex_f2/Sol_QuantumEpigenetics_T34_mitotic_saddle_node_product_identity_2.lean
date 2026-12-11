-- Prove2me | solution 2 for QuantumEpigenetics.T34_mitotic_saddle_node_product_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:03:55.208932+00:00
-- url     : https://prove2.me/submissions/a7fa44b0-5965-48cb-92c8-ca40d9efcc70


theorem solution (p p0 D : Int) (hsym : p + p0 = D) :
    p * p0 = (D - p) * (D - p0) := by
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
