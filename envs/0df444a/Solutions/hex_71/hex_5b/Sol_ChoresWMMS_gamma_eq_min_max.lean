-- Prove2me | solution 1 for ChoresWMMS.gamma_eq_min_max
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:40:34.082484+00:00
-- url     : https://prove2.me/submissions/bce17ded-5f87-4a12-a4bb-7982fac27a62

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hμ : ∀ i, 0 < WMMS I i) :
    sInf {β : ℝ | ∃ A : M → N, IsApproxWMMS I β A} =
      (univ : Finset (M → N)).inf' univ_nonempty
        (fun A => univ.sup' univ_nonempty (fun i => I.cost i (bundle A i) / WMMS I i)) ∧
    ∃ A : M → N, IsApproxWMMS I (sInf {β : ℝ | ∃ A : M → N, IsApproxWMMS I β A}) A := by
  set G : (M → N) → ℝ := fun A => univ.sup' univ_nonempty (fun i => I.cost i (bundle A i) / WMMS I i)
    with hG
  have hiff : ∀ (β : ℝ) (A : M → N), IsApproxWMMS I β A ↔ G A ≤ β := by
    intro β A
    simp only [IsApproxWMMS, hG, Finset.sup'_le_iff, mem_univ, true_implies]
    refine forall_congr' (fun i => ?_)
    rw [div_le_iff₀ (hμ i), mul_comm]
  obtain ⟨A0, -, hA0⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N)) G
  have hleast : IsLeast {β : ℝ | ∃ A : M → N, IsApproxWMMS I β A} (G A0) := by
    refine ⟨⟨A0, (hiff _ _).mpr le_rfl⟩, ?_⟩
    rintro β ⟨A, hA⟩
    rw [← hA0]
    exact le_trans (Finset.inf'_le G (mem_univ A)) ((hiff β A).mp hA)
  rw [hleast.csInf_eq]
  exact ⟨hA0.symm, A0, (hiff _ _).mpr le_rfl⟩
