-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pure_state_regime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:03:50.83817+00:00
-- url     : https://prove2.me/submissions/61af75b3-bd80-45e9-966b-b8a3adba64ce

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.PR1aux
open QuantumOnePCA369.PauliPCA
theorem pure_state_regime (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ) (ε a : ℝ)
    (hn : 1 ≤ n) (hε : 0 < ε) (h1 : sortedEig hρ.1.isHermitian 0 = 1) :
    sortedEig hρ.1.isHermitian 1 = 0 ∧
      sortedEig hρ.1.isHermitian 0 - sortedEig hρ.1.isHermitian 1 = 1 ∧
      max (1 - sortedEig hρ.1.isHermitian 0) ε = ε ∧
      (2 : ℝ) ^ n * (max (1 - sortedEig hρ.1.isHermitian 0) ε) ^ 2 /
          ((sortedEig hρ.1.isHermitian 0 - sortedEig hρ.1.isHermitian 1) ^ 3 * ε ^ 3) =
        2 ^ n / ε ∧
      (max (1 - sortedEig hρ.1.isHermitian 0) ε /
          ((sortedEig hρ.1.isHermitian 0 - sortedEig hρ.1.isHermitian 1) * ε)) ^ a = 1 := by
  set hH := hρ.1.isHermitian
  set f := hH.eigenvalues₀
  have hcard : 2 ≤ Fintype.card (Bits n) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  set i0 : Fin (Fintype.card (Bits n)) := ⟨0, by omega⟩
  set i1 : Fin (Fintype.card (Bits n)) := ⟨1, by omega⟩
  have hs0 : sortedEig hH 0 = f i0 := by
    unfold sortedEig; rw [dif_pos (show 0 < Fintype.card (Bits n) by omega)]
  have hs1 : sortedEig hH 1 = f i1 := by
    unfold sortedEig; rw [dif_pos (show 1 < Fintype.card (Bits n) by omega)]
  set e := Fintype.equivOfCardEq (α := Fin (Fintype.card (Bits n))) (β := Bits n) (Fintype.card_fin _)
  have hf : ∀ j, hH.eigenvalues (e j) = f j := by
    intro j; simp [IsHermitian.eigenvalues, f, e]
  have hf0 : ∀ j, 0 ≤ f j := fun j => (hf j) ▸ hρ.1.eigenvalues_nonneg (e j)
  have htr' : (1 : ℝ) = ∑ j, f j := by
    have := congrArg Complex.re hρ.2
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum] at this
    simp only [Complex.ofReal_re, Complex.one_re] at this
    rw [← this, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun j _ => hf j
  have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have hle : f i0 + f i1 ≤ ∑ j, f j := by
    have := Finset.add_le_sum (s := Finset.univ) (f := f) (fun j _ => hf0 j)
      (Finset.mem_univ i0) (Finset.mem_univ i1) hne.symm
    exact this
  have hz : f i1 = 0 := by
    have := hf0 i1
    rw [← hs0, h1] at hle
    linarith
  have hl2 : sortedEig hH 1 = 0 := by rw [hs1, hz]
  have hΔ : sortedEig hH 0 - sortedEig hH 1 = 1 := by rw [h1, hl2]; norm_num
  have hη : max (1 - sortedEig hH 0) ε = ε := by rw [h1]; simp [hε.le]
  refine ⟨hl2, hΔ, hη, ?_, ?_⟩
  · rw [hη, hΔ]; field_simp
  · rw [hη, hΔ, one_mul, div_self hε.ne', Real.one_rpow]
end QuantumOnePCA369.PauliPCA.PR1aux
open QuantumOnePCA369.PauliPCA in
open scoped ComplexOrder in
theorem solution :
    ∀ (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ) (ε a : ℝ), 1 ≤ n → 0 < ε → sortedEig hρ.1.isHermitian 0 = 1 → sortedEig hρ.1.isHermitian 1 = 0 ∧ sortedEig hρ.1.isHermitian 0 - sortedEig hρ.1.isHermitian 1 = 1 ∧ max (1 - sortedEig hρ.1.isHermitian 0) ε = ε ∧ (2 : ℝ) ^ n * (max (1 - sortedEig hρ.1.isHermitian 0) ε) ^ 2 / ((sortedEig hρ.1.isHermitian 0 - sortedEig hρ.1.isHermitian 1) ^ 3 * ε ^ 3) = 2 ^ n / ε ∧ (max (1 - sortedEig hρ.1.isHermitian 0) ε / ((sortedEig hρ.1.isHermitian 0 - sortedEig hρ.1.isHermitian 1) * ε)) ^ a = 1 := by
  intro n ρ hρ ε a hn hε h1
  exact QuantumOnePCA369.PauliPCA.PR1aux.pure_state_regime n ρ hρ ε a hn hε h1
