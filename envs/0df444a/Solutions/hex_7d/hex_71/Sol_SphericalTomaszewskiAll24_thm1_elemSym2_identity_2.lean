-- Prove2me | solution 2 for SphericalTomaszewskiAll24.thm1_elemSym2_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:47:47.30993+00:00
-- url     : https://prove2.me/submissions/49997b79-a55d-481b-8c54-7b00076bd95b

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution : ∀ (xs : List Int),
    2 * elemSym2 xs + (xs.map (fun x => x * x)).sum = xs.sum * xs.sum
  | [] => rfl
  | x :: xs => by
    have ih := solution xs
    change 2 * (x * xs.sum + elemSym2 xs) + (x * x + (xs.map (fun x => x * x)).sum) =
      (x + xs.sum) * (x + xs.sum)
    have h1 : (x + xs.sum) * (x + xs.sum) = x * x + 2 * (x * xs.sum) + xs.sum * xs.sum := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm xs.sum x]
      omega
    omega
