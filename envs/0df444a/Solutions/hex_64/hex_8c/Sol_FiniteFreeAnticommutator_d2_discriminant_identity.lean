-- Prove2me | solution 1 for FiniteFreeAnticommutator.d2_discriminant_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:39:42.528311+00:00
-- url     : https://prove2.me/submissions/829db237-69e5-4ef8-ae8a-0a11acf060a8

theorem solution (a1 a2 b1 b2 : Int) :
    let s1 := a1 + a2
    let s2 := a1 * a2
    let t1 := b1 + b2
    let t2 := b1 * b2
    (s1 * s1) * (t1 * t1) - 16 * s2 * t2 =
      (a1 - a2) * (a1 - a2) * (t1 * t1) + 4 * (a1 * a2) * ((b1 - b2) * (b1 - b2)) := by
  grind
