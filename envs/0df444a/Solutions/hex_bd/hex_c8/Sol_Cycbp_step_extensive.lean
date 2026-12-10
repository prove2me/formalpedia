-- Prove2me | solution 1 for Cycbp.step_extensive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T08:00:12.232217+00:00
-- url     : https://prove2.me/submissions/c73bc9db-b8de-4952-97d5-8ea4a05513a8

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

open Cycbp SimpleGraph

theorem solution {V : Type*} (k : ℕ) (G : SimpleGraph V) : G ≤ step k G := by
  intro x y h
  exact Or.inl h
