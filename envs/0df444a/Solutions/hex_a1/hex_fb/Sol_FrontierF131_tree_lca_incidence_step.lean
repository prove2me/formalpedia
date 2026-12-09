-- Prove2me | solution 1 for FrontierF131.tree_lca_incidence_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:48:21.870008+00:00
-- url     : https://prove2.me/submissions/c88cbde2-bb38-41c4-8628-587b1cc73011

theorem solution (d_p d_w : Int) :
    ((d_p + 1) - d_p) = (1 : Int) ∧ (d_w - d_w) = (0 : Int) := by
  omega
