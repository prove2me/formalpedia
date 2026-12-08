-- Prove2me | solution 1 for SignedGraphDnSNFCore.double_cover_split_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:53:11.706903+00:00
-- url     : https://prove2.me/submissions/b6bf6dbc-9745-4e41-9d20-933d3ef98552

theorem solution (d a_pos a_neg : Int) :
    ((d - a_pos) + (-a_neg) = d - (a_pos + a_neg)) ∧
    ((d - a_pos) - (-a_neg) = d - (a_pos - a_neg)) := by
  constructor <;> omega
