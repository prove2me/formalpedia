-- Prove2me | solution 1 for YM200.thm2_simplex_vertices_tree_and_oa2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:09:42.006729+00:00
-- url     : https://prove2.me/submissions/ac23c1e6-8b50-44b3-a39e-7dc5031fb270

theorem solution :
    (12 = 6 + 3 * 2) /\
    (12 = 6 * 2) /\
    (18 = 6 + 12 * 1) /\
    (18 = 18 * 1) /\
    (12 = 6 + 6 * 1) /\
    (12 = 12 * 1) :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
