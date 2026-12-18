-- Prove2me | solution 1 for MixedPB.min_share_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:32:18.994227+00:00
-- url     : https://prove2.me/submissions/171a71ec-5dbe-447c-8574-39920bbde1b9

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α B_MES : ℝ) (P₀ : Finset P) (hα : 0 ≤ α)
    (hαB : α * I.budget + costSet I P₀ ≤ B_MES)
    (π b : Fin n → ℝ) (hπ : PaymentFeasible I P₀ π) (hb : IsRebalanced I α π b)
    (αM : ℝ) (h : IsMinimumVoterBudgetShare I π b αM) :
    α ≤ αM ∧ αM ≤ B_MES / I.budget := by
  obtain ⟨L, ⟨hL, i0, hi0⟩, rfl⟩ := h
  obtain ⟨⟨hb0, hbsum⟩, L2, ⟨hL2, -⟩, hopt⟩ := hb
  obtain ⟨hπ0, hπsum⟩ := hπ
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  set u : ℝ := α * I.budget / n with hu
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hα hB.le) hn.le
  have hprof : BudgetProfile I α (fun _ => u) := by
    refine ⟨fun _ => hu0, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu]
    field_simp
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => π i + u)
    ⟨i0, Finset.mem_univ _⟩
  have hmin : IsMinimumEndowment π (fun _ => u) (π j + u) :=
    ⟨fun i => hj i (Finset.mem_univ _), j, rfl⟩
  have h1 : π j + u ≤ L2 := hopt _ _ hprof hmin
  have h2 : L2 ≤ L := hi0 ▸ hL2 i0
  have hlow : u ≤ L := by linarith [hπ0 j]
  have hup : (n : ℝ) * L ≤ B_MES := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => π i + b i) L (fun i _ => hL i)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
      hbsum] at this
    linarith
  constructor
  · rw [le_div_iff₀ hB]
    have : α * I.budget ≤ L * n := by
      rw [hu, div_le_iff₀ hn] at hlow; linarith
    linarith
  · apply div_le_div_of_nonneg_right _ hB.le
    linarith
