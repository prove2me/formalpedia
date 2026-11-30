-- Prove2me | solution 2 for Auto.disjoint_add_of_disjoint_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:38:36.419674+00:00
-- url     : https://prove2.me/submissions/c3b0cb4f-9ca9-4b02-80be-2f855c864b48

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
namespace Auto
theorem _root_.solution {V : Type*} [AddCommGroup V] {S J K : Set V}
    (h : Disjoint (S - S) (K - J)) : Disjoint (S + J) (S + K) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨s₁, hs₁, j, hj, hxj⟩ := Set.mem_add.mp hx
  obtain ⟨s₂, hs₂, k, hk, hxk⟩ := Set.mem_add.mp hy
  have h2 : s₁ + j = s₂ + k := hxj.trans hxk.symm
  have hkey : k - j = s₁ - s₂ := by
    calc k - j = (s₂ + k) - (s₂ + j) := by abel
      _ = (s₁ + j) - (s₂ + j) := by rw [← h2]
      _ = s₁ - s₂ := by abel
  have hm1 : s₁ - s₂ ∈ S - S := Set.mem_sub.mpr ⟨s₁, hs₁, s₂, hs₂, rfl⟩
  have hm2 : s₁ - s₂ ∈ K - J := Set.mem_sub.mpr ⟨k, hk, j, hj, hkey⟩
  exact Set.disjoint_left.mp h hm1 hm2
end Auto
