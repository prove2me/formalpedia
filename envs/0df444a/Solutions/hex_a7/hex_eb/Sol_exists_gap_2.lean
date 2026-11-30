-- Prove2me | solution 2 for exists_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:17.339985+00:00
-- url     : https://prove2.me/submissions/06726251-43d0-440f-abc8-7bf80b4c7d43

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    ∃ g > 0, ∀ i j, ν i ≠ ν j → g ≤ |ν i - ν j| := by
  classical
  set S := ((Finset.univ ×ˢ Finset.univ).filter (fun p : ι × ι => ν p.1 ≠ ν p.2)).image
    (fun p => |ν p.1 - ν p.2|) with hSdef
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, ?_, fun i j hij => S.min'_le _ ?_⟩
    · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (S.min'_mem hS)
      rw [← hpe]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      exact abs_pos.mpr (sub_ne_zero.mpr hp)
    · exact Finset.mem_image.mpr ⟨(i, j), by simp [hij], rfl⟩
  · exact ⟨1, one_pos, fun i j hij =>
      absurd ⟨_, Finset.mem_image.mpr ⟨(i, j), by simp [hij], rfl⟩⟩ hS⟩
