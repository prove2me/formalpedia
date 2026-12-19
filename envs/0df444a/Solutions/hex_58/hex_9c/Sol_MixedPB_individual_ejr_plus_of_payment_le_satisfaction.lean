-- Prove2me | solution 1 for MixedPB.individual_ejr_plus_of_payment_le_satisfaction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:26:27.832198+00:00
-- url     : https://prove2.me/submissions/33a50e73-404f-48ae-b117-4ac8bb64dcbb

import Theorems.hex_bf.hex_c2.Thm_MixedPB_mes_run_monotone
import Theorems.hex_27.hex_6b.Thm_MixedPB_mes_ejr_plus_core_individual
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ Pstar : Finset P) (π b : Fin n → ℝ) (αM : ℝ)
    (hb0 : ∀ i, 0 ≤ b i)
    (hπ : ∀ i, π i ≤ costSatisfaction I i P₀)
    (hmin : IsMinimumVoterBudgetShare I π b αM)
    (hmes : IsCostMESOutcome I P₀ b Pstar) :
    ∀ i, ∀ p ∈ I.approvals i, p ∉ Pstar →
      αM * I.budget / (n : ℝ) < costSatisfaction I i Pstar + I.cost p := by
  intro i p hpi hpP
  obtain ⟨u, hrun, hterm, rfl⟩ := hmes
  have hvs : ∀ S : Finset P, voterSatisfaction I I.cost i S = costSatisfaction I i S := by
    intro S
    rw [voterSatisfaction, costSatisfaction, costSet, ← Finset.filter_mem_eq_inter,
      Finset.sum_filter]
  obtain ⟨L, ⟨hL, -⟩, hαM⟩ := hmin
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hαL : αM * I.budget / (n : ℝ) = L := by
    rw [hαM]; field_simp
  rw [hαL]
  by_contra hle
  push_neg at hle
  apply mes_ejr_plus_core_individual I P₀ b hb0 u hrun hterm p hpP {i} ⟨i, by simp⟩
    (by intro j hj; rw [Finset.mem_singleton] at hj; subst hj
        simp [supporters, hpi])
  intro j hj
  rw [Finset.mem_singleton] at hj
  subst hj
  rw [hvs, hvs, Finset.card_singleton, Nat.cast_one, one_mul]
  have h1 := hL j
  have h2 := hπ j
  linarith
