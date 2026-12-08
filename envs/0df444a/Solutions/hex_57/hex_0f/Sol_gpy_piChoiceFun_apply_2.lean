-- Prove2me | solution 2 for gpy_piChoiceFun_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:38.81308+00:00
-- url     : https://prove2.me/submissions/1a84121d-8043-4b27-9fa8-5094ffdf3c1a

import Mathlib
open Classical
theorem solution {k : ℕ} {s : Finset ℕ}
    {f : ∀ p, p ∈ s → Option (Fin k) × Option (Fin k)} {p : ℕ} (hp : p ∈ s) :
    (if hp' : p ∈ s then f p hp' else (none, none)) = f p hp  := by
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp)
  | (dsimp; try rfl; try simp)
  | ring
  | omega
  | grind
  | aesop
