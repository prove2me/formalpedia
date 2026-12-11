-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm24_K2_taylor_expansion_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:42:45.147982+00:00
-- url     : https://prove2.me/submissions/2f369f01-9a9e-4386-b180-428653c406fa

theorem solution (h d : Int) :
    let g := 1 + d
    let K := 27 + 9 * d - (32 * h * h + 3) * d * d
    let lhs := 16 * g * K * K * K
               - 144 * (6 * g * g + 8 * g + 1) * K * K
               + 5184 * (2 * g * g * g + 9 * g * g + 6 * g + 1) * K
               - 46656 * (2 * g + 1) * (2 * g + 1) * (2 * g + 1)
               + 186624 * h * h * d * d * (2 * g + 3)
               - 20736 * h * h * d * d * K
    let Q := -524288 * d * d * d * d * h * h * h * h * h * h
             - 147456 * d * d * d * d * h * h * h * h
             - 13824 * d * d * d * d * h * h
             - 432 * d * d * d * d
             - 524288 * d * d * d * h * h * h * h * h * h
             - 589824 * d * d * d * h * h * h * h
             - 96768 * d * d * d * h * h
             - 4320 * d * d * d
             - 1179648 * d * d * h * h * h * h
             - 179712 * d * d * h * h
             - 6480 * d * d
             - 221184 * d * h * h * h * h
             - 311040 * d * h * h
             + 7776 * d
             - 435456 * h * h
             + 11664
    lhs = d * d * d * Q := by
  grind
