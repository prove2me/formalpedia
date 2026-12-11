-- Prove2me | solution 1 for FiniteFreeAnticommutator.d3_endpoint_Ymax_bernstein
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:41:50.300854+00:00
-- url     : https://prove2.me/submissions/4c159bfe-5d21-4eb4-8308-45bbddee046f

theorem solution (ta u V s : Int) :
    let K  := 1 - u * u
    let L  := ta * u - 1
    let s3 := ta * ta * ta - 3 * ta + 2 * u
    let W  := -2 * V * L * s
    let lhs :=
      (ta * ta - 1) * (8 * K * (W * W) * (u * W - 3 * ta * V * K)) +
      K * (8 * s3 * (3 * W - V * K) - 24 * (ta * ta - 1) * (ta - u) * W) *
        (-(W * W) - 2 * V * L * W)
    let Q0 := -K * s3
    let Q1 := -(ta * ta - 1) * (ta * (3 - u * u) - 2 * u)
    let M  := -(ta * ta * ta * (u * u + 2) - 9 * ta * ta * u +
                ta * (6 * u * u + 3) - u * u * u - 2 * u)
    lhs = 32 * (V * V * V) * K * s * (L * L) *
      (Q0 * ((1 - s) * (1 - s)) + 2 * M * s * (1 - s) + Q1 * (s * s)) := by
  grind
