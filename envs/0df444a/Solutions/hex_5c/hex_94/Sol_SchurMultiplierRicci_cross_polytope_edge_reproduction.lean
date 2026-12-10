-- Prove2me | solution 1 for SchurMultiplierRicci.cross_polytope_edge_reproduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:06:05.1615+00:00
-- url     : https://prove2.me/submissions/fe25c541-92ba-42f5-ab68-b89986ecd94b

theorem solution (sa sb : Int)
    (hsa : sa * sa = 1) (hsb : sb * sb = 1) :
    sa - (sa * sb) * (-sb) = 2 * sa ∧
    (-sb) - (sa * sb) * sa = 2 * (-sb) ∧
    (-sa * 1) + (-sa * (-1)) = 0 := by
  grind
