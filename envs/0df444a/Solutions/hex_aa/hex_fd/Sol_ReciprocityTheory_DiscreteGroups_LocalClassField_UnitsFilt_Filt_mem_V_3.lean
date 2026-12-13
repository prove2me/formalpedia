-- Prove2me | solution 3 for ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt.Filt.mem_V
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:38:39.527484+00:00
-- url     : https://prove2.me/submissions/cd5e8fd3-67b9-4bef-b650-6aafab60a306

import Mathlib
import Definitions.hex_02.hex_9d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt
open Finset
variable {R : Type*} [Field R] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G R]
open ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt.Filt
variable {G} {I : ℕ → AddSubgroup R} {e : R →+ R} (h : Filt G I e)
include h
theorem solution {n : ℕ} {u : Rˣ} : u ∈ h.V n ↔ (u : R) - 1 ∈ I n := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
