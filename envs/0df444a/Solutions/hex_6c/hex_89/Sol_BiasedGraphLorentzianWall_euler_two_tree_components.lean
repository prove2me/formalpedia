-- Prove2me | solution 1 for BiasedGraphLorentzianWall.euler_two_tree_components
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:59:06.738797+00:00
-- url     : https://prove2.me/submissions/90f5dbd5-4f3e-4ccc-a537-3a5a90628bca

theorem solution (n : Nat) (hn : n ≥ 2) :
    n - (n - 2) = 2 := by
  omega
