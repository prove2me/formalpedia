-- Prove2me | solution 1 for exists_gap
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:57:30.826881+00:00
-- url     : https://prove2.me/submissions/ef51bad4-87cf-4a89-9e31-08d22c462dce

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

theorem solution {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    ∃ g > 0, ∀ i j, ν i ≠ ν j → g ≤ |ν i - ν j| := by
  classical
  by_cases h : ∃ i j, ν i ≠ ν j
  · let s := (Finset.univ ×ˢ Finset.univ).filter (fun p : ι × ι => ν p.1 ≠ ν p.2)
    have hs : s.Nonempty := by
      obtain ⟨i, j, hij⟩ := h
      exact ⟨(i, j), by simp [s, hij]⟩
    obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun p => |ν p.1 - ν p.2|) hs
    refine ⟨|ν p.1 - ν p.2|, ?_, fun i j hij => hmin (i, j) (by simp [s, hij])⟩
    simp only [s, Finset.mem_filter] at hp
    exact abs_pos.2 (sub_ne_zero.2 hp.2)
  · push_neg at h
    exact ⟨1, one_pos, fun i j hij => absurd (h i j) hij⟩
