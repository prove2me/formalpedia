-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_svm_structured_reformulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:34:53.632363+00:00
-- url     : https://prove2.me/submissions/fba468e9-0704-4b7e-8027-c62e881b37a8

import Mathlib

theorem solution {X E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m : ℕ}
    (Φ : X → E) (x : Fin m → X) (y : Fin m → Y) (C : ℝ) (W : PiLp 2 (fun _ : Y => E)) :
    (∀ (x' : X) (y' : Y),
      inner ℝ W (WithLp.toLp 2 (Pi.single y' (Φ x')) : PiLp 2 (fun _ : Y => E)) =
        inner ℝ (W y') (Φ x')) ∧
    (1 / 2) * ‖W‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
        Finset.univ_nontrivial.erase_nonempty (fun y' => max 0 (1 - inner ℝ W
          ((WithLp.toLp 2 (Pi.single (y i) (Φ (x i))) : PiLp 2 (fun _ : Y => E)) -
            (WithLp.toLp 2 (Pi.single y' (Φ (x i))) : PiLp 2 (fun _ : Y => E))))) =
      (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) -
        (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
          (fun l => inner ℝ (W l) (Φ (x i))))) := by
  have hjoint : ∀ (x' : X) (y' : Y),
      inner ℝ W (WithLp.toLp 2 (Pi.single y' (Φ x')) : PiLp 2 (fun _ : Y => E)) =
        inner ℝ (W y') (Φ x') := by
    intro x' y'
    rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single y']
    · simp [PiLp.toLp_apply]
    · intro b _ hb
      simp [PiLp.toLp_apply, Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ y') h
  refine ⟨hjoint, ?_⟩
  rw [PiLp.norm_sq_eq_of_L2]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne := (Finset.univ_nontrivial (α := Y)).erase_nonempty (a := y i)
  set g : Y → ℝ := fun l => inner ℝ (W l) (Φ (x i)) with hg
  have hterm : ∀ y', max 0 (1 - inner ℝ W
      ((WithLp.toLp 2 (Pi.single (y i) (Φ (x i))) : PiLp 2 (fun _ : Y => E)) -
        (WithLp.toLp 2 (Pi.single y' (Φ (x i))) : PiLp 2 (fun _ : Y => E)))) =
      max 0 (1 - (g (y i) - g y')) := by
    intro y'
    rw [inner_sub_right, hjoint, hjoint]
  simp only [hterm]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun l hl => ?_
    have : g l ≤ (Finset.univ.erase (y i)).sup' hne g := Finset.le_sup' g hl
    exact max_le_max (le_refl _) (by linarith)
  · obtain ⟨l, hl, hlM⟩ := Finset.exists_mem_eq_sup' hne g
    rw [hlM]
    exact Finset.le_sup' (fun y' => max 0 (1 - (g (y i) - g y'))) hl
