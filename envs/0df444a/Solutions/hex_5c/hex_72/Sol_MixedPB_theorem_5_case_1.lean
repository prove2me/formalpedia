-- Prove2me | solution 1 for MixedPB.theorem_5_case_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:08:05.057237+00:00
-- url     : https://prove2.me/submissions/41b28cf4-70bc-411a-9823-0ff087004fe5

import Theorems.hex_bf.hex_c2.Thm_MixedPB_mes_run_monotone
import Theorems.hex_ce.hex_d6.Thm_MixedPB_mes_strong_ejr_plus_core
import Theorems.hex_25.hex_95.Thm_MixedPB_value_based_charge_le_strong_ejr_bound

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES : ℝ) (P₀ : Finset P) (π b : Fin n → ℝ)
    (vstar β : ℝ) (hVB : IsValueBasedPayment I μ B_MES P₀ π vstar)
    (hb0 : ∀ i, 0 ≤ b i) (hend : ∀ i, β ≤ π i + b i)
    (u : MESState n P) (hrun : MESRun I μ ⟨P₀, b⟩ u) (hterm : MESTerminal I u)
    (p : P) (hp : p ∉ u.chosen) (hcase : projectValue I μ p ≤ vstar)
    (N' : Finset (Fin n)) (hne : (N' ∩ supporters I p).Nonempty)
    (hviol : ∀ i ∈ N', voterSatisfaction I (fun q => μ q *
        min (I.cost q / ((N' ∩ supporters I q).card * μ q))
          (I.cost p / ((N' ∩ supporters I p).card * μ p))) i (insert p u.chosen) ≤ β) :
    False := by
  obtain ⟨hμ, -, rfl⟩ := hVB
  set ν : P → ℝ := fun q => μ q * min (I.cost q / ((N' ∩ supporters I q).card * μ q))
    (I.cost p / ((N' ∩ supporters I p).card * μ p)) with hν
  have hP₀u : P₀ ⊆ u.chosen :=
    (MixedPB.mes_run_monotone I μ (fun q => (hμ q).le) _ u hrun hb0).1
  refine MixedPB.mes_strong_ejr_plus_core I μ hμ P₀ b hb0 u hrun hterm p hp N' hne ?_
  intro i hi
  -- pre-allocation payments are bounded by the ν-weight of `P₀`
  have hpay : valueBasedPayment I μ P₀ vstar i ≤ voterSatisfaction I ν i P₀ := by
    have hsat : voterSatisfaction I ν i P₀ = ∑ q ∈ P₀ ∩ I.approvals i, ν q := by
      unfold voterSatisfaction
      rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    rw [hsat]
    unfold valueBasedPayment
    refine Finset.sum_le_sum fun q hq => ?_
    have hqi : q ∈ I.approvals i := (Finset.mem_inter.1 hq).2
    have hiq : i ∈ supporters I q := by simp [supporters, hqi]
    exact MixedPB.value_based_charge_le_strong_ejr_bound I μ hμ vstar p q hcase N'
      ⟨i, Finset.mem_inter.2 ⟨hi, hiq⟩⟩ hne
  -- split `insert p P*` into `P₀` and `insert p (P* \ P₀)`
  have hsplit : voterSatisfaction I ν i (insert p u.chosen) =
      voterSatisfaction I ν i P₀ + voterSatisfaction I ν i (insert p (u.chosen \ P₀)) := by
    have hpP₀ : p ∉ P₀ := fun h => hp (hP₀u h)
    have hpd : p ∉ u.chosen \ P₀ := fun h => hp (Finset.mem_sdiff.1 h).1
    unfold voterSatisfaction
    rw [Finset.sum_insert hp, Finset.sum_insert hpd, ← Finset.sum_sdiff hP₀u]
    ring
  have h1 := hviol i hi
  have h2 := hend i
  rw [hsplit] at h1
  linarith
