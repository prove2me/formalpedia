-- Prove2me | solution 1 for QuantumEpigenetics.T30_yamanaka_collapse_witness_d3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:03:58.278157+00:00
-- url     : https://prove2.me/submissions/fee34a52-ce44-49b9-b560-b9c35643ac71


theorem solution :
    let d := (3 : Int)
    let kappa := (4 : Int)
    let delta24 := (34 : Int)
    let g24 := (3 : Int)
    (4 * (d - 1) * delta24 < d * kappa * 24) ∧
    (d * kappa * 24 < 4 * (d - 1) * (delta24 + g24)) := by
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
