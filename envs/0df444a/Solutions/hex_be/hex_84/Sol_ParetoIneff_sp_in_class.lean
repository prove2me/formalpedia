-- Prove2me | solution 1 for ParetoIneff.sp_in_class
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-11T17:22:06.785577+00:00
-- url     : https://prove2.me/submissions/7ebb470e-bdbb-4db1-8402-bb34da337d46

import Mathlib
import Definitions.hex_19.hex_18.Def_ParetoIneff_Mech_HasEquilibria
import Definitions.hex_9d.hex_2b.Def_ParetoIneff_Mech_TaskIndepAnon
import Definitions.hex_b9.hex_c2.Def_ParetoIneff_SP
import Theorems.hex_7a.hex_f4.Thm_ParetoIneff_footnote_10
import Theorems.hex_24.hex_20.Thm_ParetoIneff_lemma_2
import Theorems.hex_42.hex_7b.Thm_ParetoIneff_lemma_3

open NNReal ParetoIneff

private lemma sp_isComponents {n : ℕ} (α : ℝ) (τ : TieRule n) (m : ℕ) :
    (SP α τ).IsComponents m (fun j => SPComp α (τ.pick m j)) := by
  intro s
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem solution {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (hα : 1 < α) (τ : TieRule n) :
    (SP α τ).TaskIndepAnon ∧ (SP α τ).HasEquilibria := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, ?_⟩
  · intro m
    refine ⟨fun j => SPComp α (τ.pick m j), sp_isComponents α τ m, ?_⟩
    intro j v hv_inj π s hs
    let τ' : TieRule n := ⟨fun _ _ => τ.pick m j, fun _ _ => τ.pick_min m j⟩
    let t₁ : Fin n → Fin 1 → ℝ≥0 := fun i _ => v i
    let s₁ : Fin n → Fin 1 → ℝ≥0 := fun i _ => s i
    have hs₁ : s₁ ∈ (SP α τ').Q 1 t₁ := by
      change (SP α τ').IsEq 1 t₁ s₁
      rw [ParetoIneff.footnote_10 (SP α τ') 1 (fun j' => SPComp α (τ'.pick 1 j'))
        (sp_isComponents α τ' 1)]
      intro j'
      exact hs
    have hlem2 := ParetoIneff.lemma_2 hn α hα.le τ' 1 t₁ s₁ hs₁ 0
    let w : Fin n := (SPComp α (τ.pick m j)).alloc s
    have hw_le : (v w : ℝ) ≤ α * ((⨅ i, v i : ℝ≥0) : ℝ) := hlem2
    let t₂ : Fin n → Fin 1 → ℝ≥0 := fun i _ => v (π i)
    let k₂ : Fin 1 → Fin n := fun _ => π.symm w
    have hinf_eq : (⨅ i, v (π i)) = ⨅ i, v i := Equiv.iInf_comp π
    have hk₂ : ∀ j' : Fin 1, (t₂ (k₂ j') j' : ℝ) ≤ α * ((⨅ i, t₂ i j' : ℝ≥0) : ℝ) := by
      intro _
      simpa [t₂, k₂, hinf_eq] using hw_le
    obtain ⟨s₂, hs₂Q, hs₂_prop⟩ := ParetoIneff.lemma_3 hn α hα τ' 1 t₂ k₂ hk₂
    have hs₂_eq : (SPComp α (τ.pick m j)).IsEq (v ∘ π) (col s₂ 0) := by
      have hdecomp := (ParetoIneff.footnote_10 (SP α τ') 1 (fun j' => SPComp α (τ'.pick 1 j'))
        (sp_isComponents α τ' 1) t₂ s₂).mp hs₂Q 0
      exact hdecomp
    have hcond : (0 < ⨅ i, t₂ i 0) ∨ (∀ i, t₂ i 0 = 0 → i = k₂ 0) := by
      by_cases hpos : 0 < ⨅ i, t₂ i 0
      · exact Or.inl hpos
      · right
        have hinf0 : (⨅ i, v i) = 0 := by
          have : (⨅ i, t₂ i 0) = 0 := le_antisymm (not_lt.mp hpos) bot_le
          simpa [t₂, hinf_eq] using this
        have hvw0 : v w = 0 := by
          rw [hinf0] at hw_le
          simp only [NNReal.coe_zero, mul_zero] at hw_le
          exact NNReal.coe_eq_zero.mp (le_antisymm hw_le (v w).2)
        intro i hi
        have hvi : v (π i) = v w := by simpa [t₂, hvw0] using hi
        have hpi : π i = w := hv_inj hvi
        simpa [k₂, hpi] using (π.symm_apply_apply i).symm
    have hwin := (hs₂_prop 0).2 hcond
    refine ⟨col s₂ 0, hs₂_eq, ?_⟩
    simpa [SP, SPComp, τ', k₂, w] using hwin
  · intro m t
    have hfast : ∀ j : Fin m, ∃ i : Fin n, t i j = ⨅ i', t i' j := by
      intro j
      obtain ⟨i, hi⟩ := Finite.exists_min (fun i : Fin n => t i j)
      exact ⟨i, le_antisymm (le_ciInf hi) (ciInf_le (OrderBot.bddBelow _) i)⟩
    choose k hk_eq using hfast
    have hk : ∀ j, (t (k j) j : ℝ) ≤ α * ((⨅ i, t i j : ℝ≥0) : ℝ) := by
      intro j
      rw [hk_eq j]
      have hnn : (0 : ℝ) ≤ ((⨅ i, t i j : ℝ≥0) : ℝ) := (⨅ i, t i j).2
      nlinarith
    obtain ⟨s, hsQ, _⟩ := ParetoIneff.lemma_3 hn α hα τ m t k hk
    exact ⟨s, hsQ⟩
