-- Prove2me | solution 1 for Auto.diam_capInterval
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T12:17:49.693992+00:00
-- url     : https://prove2.me/submissions/6c35c90a-75c0-4321-8424-389c447a036f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace

theorem solution {w t : ℝ} (_hw : 0 < w) :
    ∀ s ∈ capInterval w t, ∀ s' ∈ capInterval w t, |s - s'| ≤ w := by
  intro s hs s' hs'
  simp only [capInterval, Set.mem_Icc] at hs hs'
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
