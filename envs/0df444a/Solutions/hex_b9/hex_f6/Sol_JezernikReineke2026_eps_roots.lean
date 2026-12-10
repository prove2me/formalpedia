-- Prove2me | solution 1 for JezernikReineke2026.eps_roots
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:25:15.880372+00:00
-- url     : https://prove2.me/submissions/1089c428-6975-4c9f-b7d2-6f18795ba1ce

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

open Module Filter Topology
open JezernikReineke2026

theorem solution (k : ℕ) : Ppoly k (epsOpt k) = 0 ∧ Ppoly k (epsHat k) = 0 ∧ Ppoly k 1 = -1 := by
  have hs : Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5) ^ 2 = (k : ℝ) ^ 2 - 2 * k + 5 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg ((k : ℝ) - 1)])
  unfold Ppoly epsHat epsOpt
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hs]
