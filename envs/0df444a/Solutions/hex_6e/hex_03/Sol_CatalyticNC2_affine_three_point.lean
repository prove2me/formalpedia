-- Prove2me | solution 1 for CatalyticNC2.affine_three_point
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:00:16.869843+00:00
-- url     : https://prove2.me/submissions/e0bdac9d-4b16-49ba-ac9c-2cbc9fcbc11f

import Mathlib

theorem solution {V β : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup β] [Module (ZMod 2) β] (c : β) (L : V →ₗ[ZMod 2] β) (r h : V) :
    c + L h = (c + L 0) + (c + L r) + (c + L (r + h)) := by
  have h2 : ∀ y : β, y + y = 0 := fun y => by
    have h0 : (2 : ZMod 2) • y = 0 := by
      rw [show (2 : ZMod 2) = 0 from by decide, zero_smul]
    rwa [two_smul] at h0
  rw [map_add, map_zero]
  have e : c + 0 + (c + L r) + (c + (L r + L h)) = (c + c) + (L r + L r) + (c + L h) := by
    abel
  rw [e, h2, h2, zero_add, zero_add]
