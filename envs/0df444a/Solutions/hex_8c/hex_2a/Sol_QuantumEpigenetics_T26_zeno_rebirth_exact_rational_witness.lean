-- Prove2me | solution 1 for QuantumEpigenetics.T26_zeno_rebirth_exact_rational_witness
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:04:03.016293+00:00
-- url     : https://prove2.me/submissions/965fd57b-b60b-466a-83dc-45d396ac4097


theorem solution :
    let kappa := (64 : Int)
    let delta := (21 : Int)
    let omega := (12 : Int)
    let g := (25 : Int)
    let m := kappa / 2 - delta
    let y20 := (-3 : Int)
    let z20 := (4 : Int)
    let s := (9 : Int)
    (0 < m ∧ m < omega) ∧
    (2 * m * m < m * m + omega * omega ∧ m * m + omega * omega < m * g) ∧
    ((s - g) * y20 - omega * z20 = 0 ∧ s * z20 + omega * y20 = 0) ∧
    (16 * (y20 * y20 + z20 * z20) = 400 ∧ 16 * (s + delta) = 8 * kappa * 15 / 16) := by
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
