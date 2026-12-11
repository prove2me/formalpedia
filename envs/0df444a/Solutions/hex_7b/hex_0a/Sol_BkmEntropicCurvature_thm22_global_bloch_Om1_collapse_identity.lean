-- Prove2me | solution 1 for BkmEntropicCurvature.thm22_global_bloch_Om1_collapse_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:22:34.86557+00:00
-- url     : https://prove2.me/submissions/8c991d0b-b863-4678-9b27-35c305c38271

theorem solution (g eta r s c ar : Int) :
    let ry := r * s
    let rz := r * c
    ((4 * g * rz - 2 * eta * g) * (ar * s) + (-4 * g * ry) * (ar * c) - 2 * eta * g * ry)
      + 4 * eta * g * s * ar
    = 2 * eta * g * (ar - r) * s := by
  grind
