-- Prove2me | solution 1 for Auto.disjoint_add_of_disjoint_sub
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T12:19:43.099613+00:00
-- url     : https://prove2.me/submissions/1766a523-07fe-4948-adc9-b19278163031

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
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap

theorem solution {V : Type*} [AddCommGroup V] {S J K : Set V}
    (h : Disjoint (S - S) (K - J)) : Disjoint (S + J) (S + K) := by
  rw [Set.disjoint_left]
  rintro x ⟨s₁, hs₁, j, hj, rfl⟩ ⟨s₂, hs₂, k, hk, hx⟩
  have hx' : s₂ + k = s₁ + j := hx
  have heq : s₁ - s₂ = k - j := by
    rw [sub_eq_sub_iff_add_eq_add, ← hx']
    abel
  exact Set.disjoint_left.mp h (Set.sub_mem_sub hs₁ hs₂) (heq ▸ Set.sub_mem_sub hk hj)
