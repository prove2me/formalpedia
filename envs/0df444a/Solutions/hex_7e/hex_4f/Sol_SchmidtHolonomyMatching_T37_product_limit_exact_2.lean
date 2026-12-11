-- Prove2me | solution 2 for SchmidtHolonomyMatching.T37_product_limit_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:41:00.111465+00:00
-- url     : https://prove2.me/submissions/0ed4e171-d05a-4b96-a25c-de0d3e9cc58e

theorem solution (q : Int) (hq : 0 < q) :
    q / (2 * q - q) = 1 := by
  have h1 : 2 * q - q = q := by omega
  rw [h1]
  exact Int.ediv_self (by omega)
