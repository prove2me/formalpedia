-- Prove2me | solution 1 for MixedPB.min_share_null_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:11:04.342304+00:00
-- url     : https://prove2.me/submissions/8758775d-3ef1-48bd-9575-02457e934b33

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (hB : 0 < I.budget) (b : Fin n → ℝ)
    (hb : IsRebalanced I α (fun _ => 0) b) (αM : ℝ)
    (h : IsMinimumVoterBudgetShare I (fun _ => 0) b αM) : αM = α := by
  obtain ⟨L, ⟨hL, i0, hi0⟩, rfl⟩ := h
  obtain ⟨⟨-, hsum⟩, L2, ⟨hL2, -⟩, hopt⟩ := hb
  simp only [zero_add] at hL hi0 hL2
  have hn : (0 : ℝ) < n := by
    have : 0 < n := Fin.pos i0
    exact_mod_cast this
  set u : ℝ := α * I.budget / n with hu
  have hprof : BudgetProfile I α (fun _ => u) := by
    refine ⟨fun _ => div_nonneg (mul_nonneg hα hB.le) hn.le, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu]
    field_simp
  have hmin : IsMinimumEndowment (fun _ => (0 : ℝ)) (fun _ => u) u :=
    ⟨fun _ => by simp, i0, by simp⟩
  have h1 : u ≤ L2 := hopt _ _ hprof hmin
  have h2 : L2 ≤ L := hi0 ▸ hL2 i0
  have h3 : (n : ℝ) * L ≤ α * I.budget := by
    have := Finset.card_nsmul_le_sum Finset.univ b L (fun i _ => hL i)
    simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] using this
  have h4 : L ≤ u := by
    rw [hu, le_div_iff₀ hn]; linarith
  have hLu : L = u := le_antisymm h4 (h1.trans h2)
  rw [hLu, hu]
  field_simp
