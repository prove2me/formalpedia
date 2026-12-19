-- Prove2me | solution 1 for MixedPB.rebalanced_budget_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:55:02.845053+00:00
-- url     : https://prove2.me/submissions/f068e490-4892-4b41-bbbc-f12ddaaab6bf

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α : ℝ) (π b : Fin n → ℝ)
    (h : IsPreallocationProfile I P₀ α π b) :
    ∀ i, α * I.budget / n - π i ≤ b i ∧ α * I.budget / n - costSet I P₀ ≤ b i := by
  obtain ⟨hα, ⟨hπ, hπsum⟩, ⟨hbprof, L, ⟨hLle, _⟩, hLmax⟩⟩ := h
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  set T := α * I.budget
  have hT : 0 ≤ T := mul_nonneg hα I.budget_pos.le
  -- uniform profile
  set b' : Fin n → ℝ := fun _ => T / n
  have hb' : BudgetProfile I α b' := by
    refine ⟨fun _ => div_nonneg hT hn.le, ?_⟩
    simp only [b', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rfl
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, I.n_pos⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hjmin⟩ := Finset.exists_min_image Finset.univ (fun i => π i + b' i) hne
  have hL' : IsMinimumEndowment π b' (π j + b' j) :=
    ⟨fun i => hjmin i (Finset.mem_univ i), ⟨j, rfl⟩⟩
  have hLge : π j + b' j ≤ L := hLmax b' _ hb' hL'
  intro i
  have h1 := hLle i
  have hπi : π i ≤ costSet I P₀ :=
    le_trans (Finset.single_le_sum (f := π) (fun k _ => hπ k) (Finset.mem_univ i)) hπsum
  have hπj := hπ j
  simp only [b'] at hLge
  constructor <;> linarith
