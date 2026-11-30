-- Prove2me | solution 1 for FourBlockIP.FPT.lemma_1_maximizer_flat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:29:16.292319+00:00
-- url     : https://prove2.me/submissions/df3118a1-5977-4c16-a49f-557d20272fe9

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity

open FourBlockIP.FPT

theorem solution {m : ℕ} (g : (Fin m → ℤ) → ℝ) (hg : IntMidpointConvex g)
    (x p : Fin m → ℤ) (h1 : g (x - p) ≤ g x) (h2 : g (x + p) ≤ g x) :
    g (x - p) = g x ∧ g (x + p) = g x := by
  have h := hg x p
  constructor <;> linarith
