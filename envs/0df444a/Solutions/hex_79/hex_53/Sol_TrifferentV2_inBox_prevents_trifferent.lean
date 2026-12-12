-- Prove2me | solution 1 for TrifferentV2.inBox_prevents_trifferent
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:30:12.32151+00:00
-- url     : https://prove2.me/submissions/42e76c78-9a9f-4d37-85b2-860296e2f843

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution :
    ∀ (x y z b : Word),
      inBox x b = true → inBox y b = true → inBox z b = true →
      trifferentAt x y z = false
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, [], hx, _, _ => by simp [inBox] at hx
  | a :: xs, d :: ys, e :: zs, c :: bs, hx, hy, hz => by
    simp only [inBox, Bool.and_eq_true] at hx hy hz
    have hhead : isRainbowTriple a d e = false := by
      have aux : ∀ a' d' e' c' : Sym,
          (a' != c') = true → (d' != c') = true → (e' != c') = true →
          isRainbowTriple a' d' e' = false := by
        decide
      exact aux a d e c hx.1 hy.1 hz.1
    have htail := solution xs ys zs bs hx.2 hy.2 hz.2
    simp [trifferentAt, hhead, htail]
