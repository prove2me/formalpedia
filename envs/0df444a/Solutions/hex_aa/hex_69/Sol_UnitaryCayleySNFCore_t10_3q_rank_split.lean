-- Prove2me | solution 1 for UnitaryCayleySNFCore.t10_3q_rank_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:59:26.956967+00:00
-- url     : https://prove2.me/submissions/6aa05ce1-cdac-48e3-bbe5-5bc72d731068

theorem solution (q : Nat) (hq : q >= 5) :
    (q + 2) + (q - 4) + 3 + (q - 1) = 3 * q := by omega
