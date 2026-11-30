-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.good_level
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:59:38.098606+00:00
-- url     : https://prove2.me/submissions/78f328a9-4b8f-4a7c-8183-9a7eaea835c7

import Theorems.hex_8a.hex_8e.Thm_PauliMixedness_Randomized_pauli_influence_detectable
import Theorems.hex_98.hex_e1.Thm_PauliMixedness_Randomized_Aux_trace_norm_energy
import Theorems.hex_f0.hex_38.Thm_PauliMixedness_Randomized_Aux_basis_energy_le
import Theorems.hex_3a.hex_56.Thm_PauliMixedness_Randomized_Aux_outcome_facts
import Theorems.hex_b2.hex_7b.Thm_PauliMixedness_Randomized_Aux_fourierCoeff_eq_sum

open PauliMixedness.Randomized

namespace PMAux.GL

/-- Regrouping the Pauli influence by weight. -/
lemma influence_by_weight {N : ℕ} (b : Finset (Fin N) → ℝ) :
    (∑ S : Finset (Fin N), if S = ∅ then 0 else (3 : ℝ)^S.card * b S ^ 2) =
      ∑ w ∈ Finset.Icc 1 N, (3 : ℝ)^w *
        ∑ S : Finset (Fin N), if S.card = w then b S ^ 2 else 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  have hcard : S.card ≤ N := by
    simpa using Finset.card_le_univ S
  by_cases hS : S = ∅
  · subst hS
    simp only [if_true, Finset.card_empty]
    symm
    apply Finset.sum_eq_zero
    intro w hw
    have : (0 : ℕ) ≠ w := by
      have := (Finset.mem_Icc.mp hw).1; omega
    simp [this]
  · rw [if_neg hS]
    have hne : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [Finset.sum_eq_single S.card]
    · simp
    · intro w _ hw
      simp [Ne.symm hw]
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨hne, hcard⟩) h

lemma key (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε)
    (ρ : Operator N) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hL : ε ^ 2 ≤ totalPauliEnergy ρ)
    (p : Setting N → PMF (Cube N)) (hp : ∀ P x, mass (p P) x = outcomeMass ρ P x)
    (i : ℕ) (P : Setting N)
    (hgood : (3 : ℝ)^((i : ℤ) - 2) * totalPauliEnergy ρ ≤ pauliInfluence ρ P) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ N ∧
          (3 : ℝ)^i ≤ 9 * N * 3^w ∧
          WiseCorrelated (p P) (ε^2 / 4) w ((3 : ℝ)^i / (9 * N * 3^w)) := by
  set L := totalPauliEnergy ρ with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set b : Finset (Fin N) → ℝ := fun S => basisCoeff ρ P S with hb
  have hfc : ∀ S, fourierCoeff (p P) S = b S := by
    intro S
    rw [Aux.fourierCoeff_eq_sum]
    simp_rw [hp]
    exact ((Aux.outcome_facts N hN).1 ρ hρ P).2.2 S
  set E : ℕ → ℝ := fun w => ∑ S : Finset (Fin N), if S.card = w then b S ^ 2 else 0 with hE
  have hwE : ∀ w, weightEnergy (p P) w = E w := by
    intro w; unfold weightEnergy; simp_rw [hfc]; rfl
  have hfE : fourierEnergy (p P) ≤ L := by
    unfold fourierEnergy; simp_rw [hfc]
    exact Aux.basis_energy_le N ρ P
  have hEle : ∀ w, 1 ≤ w → E w ≤ fourierEnergy (p P) := by
    intro w hw
    unfold fourierEnergy; simp_rw [hfc]
    apply Finset.sum_le_sum
    intro S _
    by_cases hc : S.card = w
    · have hS : S ≠ ∅ := by
        intro h; subst h; simp at hc; omega
      simp [hc, hS]
    · rw [if_neg hc]
      split_ifs <;> positivity
  have hinf : pauliInfluence ρ P = ∑ w ∈ Finset.Icc 1 N, (3 : ℝ)^w * E w := by
    unfold pauliInfluence; exact influence_by_weight b
  -- pigeonhole
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl _, hN⟩⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨w, hw, hwbig⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => (3 : ℝ)^((i : ℤ) - 2) * L / N) (g := fun w => (3 : ℝ)^w * E w) (by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      rw [← hinf]
      have : ((N + 1 - 1 : ℕ) : ℝ) = N := by simp
      rw [this, mul_div_cancel₀ _ hNpos.ne']
      exact hgood)
  obtain ⟨hw1, hwN⟩ := Finset.mem_Icc.mp hw
  have h3 : (3 : ℝ)^((i : ℤ) - 2) = (3 : ℝ)^i / 9 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  rw [h3] at hwbig
  set β := (3 : ℝ)^i / (9 * N * 3^w) with hβ
  have h3w : (0 : ℝ) < 3^w := by positivity
  have hβL : β * L ≤ E w := by
    rw [hβ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := hwbig
    rw [div_le_iff₀ hNpos] at this
    nlinarith
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := by
    have : β * L ≤ 1 * L := by
      have := hEle w hw1; linarith
    exact le_of_mul_le_mul_right this hLpos
  refine ⟨w, hw1, hwN, ?_, ?_, ?_⟩
  · rw [hβ, div_le_one (by positivity)] at hβ1; exact hβ1
  · rw [hwE]
    calc β * fourierEnergy (p P) ≤ β * L := mul_le_mul_of_nonneg_left hfE hβ0
      _ ≤ E w := hβL
  · rw [hwE]
    calc β * (ε ^ 2 / 4) ≤ β * L := by
          apply mul_le_mul_of_nonneg_left _ hβ0; nlinarith [sq_nonneg ε]
      _ ≤ E w := hβL

end PMAux.GL

open Classical in
theorem solution (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 2)
    (ρ : Operator N) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hfar : ε ≤ QAlgorithms.traceNorm (ρ - maximallyMixed N))
    (p : Setting N → PMF (Cube N)) (hp : ∀ P x, mass (p P) x = outcomeMass ρ P x) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧
      (3 : ℝ)^N / ((3 : ℝ)^i * N) ≤
        ((Finset.univ.filter (fun P : Setting N => ∃ w : ℕ, 1 ≤ w ∧ w ≤ N ∧
          (3 : ℝ)^i ≤ 9 * N * 3^w ∧
          WiseCorrelated (p P) (ε^2 / 4) w ((3 : ℝ)^i / (9 * N * 3^w)))).card : ℝ) := by
  have hT := (Aux.trace_norm_energy N ρ hρ).1
  have hL : ε ^ 2 ≤ totalPauliEnergy ρ := by
    have : ε ^ 2 ≤ QAlgorithms.traceNorm (ρ - maximallyMixed N) ^ 2 := by
      apply pow_le_pow_left₀ hε.le hfar
    linarith
  obtain ⟨i, hi1, hiN, hfrac⟩ := pauli_influence_detectable N hN ρ hρ
  refine ⟨i, hi1, hiN, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h3N : (0 : ℝ) < 3 ^ N := by positivity
  have hsub := Finset.card_le_card (s := Finset.univ.filter (fun P : Setting N =>
      (3 : ℝ)^((i : ℤ) - 2) * totalPauliEnergy ρ ≤ pauliInfluence ρ P))
    (t := Finset.univ.filter (fun P : Setting N => ∃ w : ℕ, 1 ≤ w ∧ w ≤ N ∧
          (3 : ℝ)^i ≤ 9 * N * 3^w ∧
          WiseCorrelated (p P) (ε^2 / 4) w ((3 : ℝ)^i / (9 * N * 3^w)))) (by
      intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact PMAux.GL.key N hN ε hε ρ hρ hL p hp i P hP)
  have hsubR : ((Finset.univ.filter (fun P : Setting N =>
      (3 : ℝ)^((i : ℤ) - 2) * totalPauliEnergy ρ ≤ pauliInfluence ρ P)).card : ℝ) ≤
      ((Finset.univ.filter (fun P : Setting N => ∃ w : ℕ, 1 ≤ w ∧ w ≤ N ∧
          (3 : ℝ)^i ≤ 9 * N * 3^w ∧
          WiseCorrelated (p P) (ε^2 / 4) w ((3 : ℝ)^i / (9 * N * 3^w)))).card : ℝ) :=
    by exact_mod_cast hsub
  refine le_trans ?_ hsubR
  rw [le_div_iff₀ h3N] at hfrac
  rw [zpow_neg, zpow_natCast] at hfrac
  rw [div_le_iff₀ (by positivity)]
  have h3i : (0 : ℝ) < 3 ^ i := by positivity
  calc (3 : ℝ) ^ N = ((3 ^ i)⁻¹ / N * 3 ^ N) * (3 ^ i * N) := by
        field_simp
    _ ≤ _ := by gcongr
