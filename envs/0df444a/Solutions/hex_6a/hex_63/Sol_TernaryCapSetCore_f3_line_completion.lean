-- Prove2me | solution 1 for TernaryCapSetCore.f3_line_completion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:03:02.47596+00:00
-- url     : https://prove2.me/submissions/b0354f99-7a31-470c-9333-cb3ae1561587

import Definitions.hex_29.hex_11.Def_TernaryCapSetCore_90ATV1

open TernaryCapSetCore

theorem solution {d : Nat} (x y : Fin d → Int) :
    let z : Fin d → Int := fun i => -(x i + y i)
    (∀ i : Fin d, (x i + y i + z i) % 3 = 0) ∧
    (∀ w : Fin d → Int, (∀ i, (x i + y i + w i) % 3 = 0) → ∀ i, w i % 3 = z i % 3) := by
  dsimp only
  constructor
  · intro i
    have h0 : x i + y i + -(x i + y i) = 0 := by omega
    rw [h0]; rfl
  · intro w hw i
    have hwi := hw i
    omega
