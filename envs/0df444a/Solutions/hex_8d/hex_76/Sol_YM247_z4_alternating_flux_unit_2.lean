-- Prove2me | solution 2 for YM247.z4_alternating_flux_unit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:23:41.964483+00:00
-- url     : https://prove2.me/submissions/e9781f2e-4c0d-4922-a539-30600049c717

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution (x : Vec4) :
    (z4PlaqFlux 0 1 x) * (z4PlaqFlux 0 1 x) = 1 ∧
    (z4PlaqFlux 0 2 x) * (z4PlaqFlux 0 2 x) = 1 ∧
    (z4PlaqFlux 0 3 x) * (z4PlaqFlux 0 3 x) = 1 ∧
    (z4PlaqFlux 1 2 x) * (z4PlaqFlux 1 2 x) = 1 ∧
    (z4PlaqFlux 1 3 x) * (z4PlaqFlux 1 3 x) = 1 ∧
    (z4PlaqFlux 2 3 x) * (z4PlaqFlux 2 3 x) = 1 := by
  rcases x with ⟨x0, x1, x2, x3⟩
  have stepMod : ∀ a : Int, ((a + 1) % 2 - a % 2) * ((a + 1) % 2 - a % 2) = 1 := by
    intro a
    have h0 : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h0 with h | h
    · have h1 : (a + 1) % 2 = 1 := by omega
      rw [h, h1]; rfl
    · have h1 : (a + 1) % 2 = 0 := by omega
      rw [h, h1]; rfl
  have s0 := stepMod x0
  have s1 := stepMod x1
  have s2 := stepMod x2
  simp only [z4PlaqFlux, z4AltPot, z4Shift]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (x0 + 1) % 2 - x0 % 2 - (0 - 0) = (x0 + 1) % 2 - x0 % 2 := by omega
    rw [e]; exact s0
  · have e : (x0 + 1) % 2 + x1 % 2 - (x0 % 2 + x1 % 2) - (0 - 0) = (x0 + 1) % 2 - x0 % 2 := by omega
    rw [e]; exact s0
  · have e : (x0 + 1) % 2 + x1 % 2 + x2 % 2 - (x0 % 2 + x1 % 2 + x2 % 2) - (0 - 0) = (x0 + 1) % 2 - x0 % 2 := by omega
    rw [e]; exact s0
  · have e : x0 % 2 + (x1 + 1) % 2 - (x0 % 2 + x1 % 2) - (x0 % 2 - x0 % 2) = (x1 + 1) % 2 - x1 % 2 := by omega
    rw [e]; exact s1
  · have e : x0 % 2 + (x1 + 1) % 2 + x2 % 2 - (x0 % 2 + x1 % 2 + x2 % 2) - (x0 % 2 - x0 % 2) = (x1 + 1) % 2 - x1 % 2 := by omega
    rw [e]; exact s1
  · have e : x0 % 2 + x1 % 2 + (x2 + 1) % 2 - (x0 % 2 + x1 % 2 + x2 % 2) - (x0 % 2 + x1 % 2 - (x0 % 2 + x1 % 2)) = (x2 + 1) % 2 - x2 % 2 := by omega
    rw [e]; exact s2
