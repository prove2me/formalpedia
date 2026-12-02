-- Prove2me | solution 1 for HighUncertHT.Game.eq_57
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:13:19.119806+00:00
-- url     : https://prove2.me/submissions/3b976e32-e458-4516-820e-3b4c284cf668

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_2c.hex_d9.Def_HighUncertHT_Game_Skorokhod
import Definitions.hex_73.hex_35.Def_HighUncertHT_Game_Lindley

namespace HighUncertHT.Game.K1

variable {L : ℕ}

/-- `S_k = n^{-1/2} Σ_{j=1}^k (J^{tot}_j - 1)` -/
noncomputable def Sp (n : ℕ) (J : ℕ → Fin L → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (Real.sqrt n)⁻¹ * (∑ ℓ, J (j + 1) ℓ - 1)

/-- `max_{j ≤ k} (S_j)⁻` -/
noncomputable def Mx (n : ℕ) (J : ℕ → Fin L → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one (fun j => max (-Sp n J j) 0)

lemma le_Mx (n : ℕ) (J : ℕ → Fin L → ℝ) {j k : ℕ} (h : j ≤ k) :
    max (-Sp n J j) 0 ≤ Mx n J k :=
  Finset.le_sup' (fun j => max (-Sp n J j) 0) (Finset.mem_range.2 (Nat.lt_succ_of_le h))

lemma Mx_nonneg (n : ℕ) (J : ℕ → Fin L → ℝ) (k : ℕ) : 0 ≤ Mx n J k :=
  (le_max_right _ _).trans (le_Mx n J (Nat.zero_le k))

lemma Mx_succ (n : ℕ) (J : ℕ → Fin L → ℝ) (k : ℕ) :
    Mx n J (k + 1) = max (Mx n J k) (max (-Sp n J (k + 1)) 0) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hj) with h | h
    · exact (le_Mx n J (Nat.lt_succ_iff.1 h)).trans (le_max_left _ _)
    · rw [h]; exact le_max_right _ _
  · apply max_le
    · apply Finset.sup'_le
      intro j hj
      exact le_Mx n J (by have := Finset.mem_range.1 hj; omega)
    · exact le_Mx n J le_rfl

/-- the Lindley recursion solves the discrete Skorokhod problem: `W_k = S_k + max_{j ≤ k} S_j⁻` -/
lemma lindley_eq (n : ℕ) (J : ℕ → Fin L → ℝ) (k : ℕ) :
    lindley n J k = Sp n J k + Mx n J k := by
  induction k with
  | zero => simp [lindley, Sp, Mx]
  | succ k ih =>
    rw [lindley, ih, Mx_succ]
    have hS : Sp n J (k + 1) = Sp n J k + (Real.sqrt n)⁻¹ * (∑ ℓ, J (k + 1) ℓ - 1) := by
      unfold Sp; rw [Finset.sum_range_succ]
    rw [hS]
    have h0 := Mx_nonneg n J k
    set a := Sp n J k + (Real.sqrt n)⁻¹ * (∑ ℓ, J (k + 1) ℓ - 1)
    set b := Mx n J k
    rw [show Sp n J k + b + (Real.sqrt n)⁻¹ * (∑ ℓ, J (k + 1) ℓ - 1) = a + b by ring]
    simp only [max_def]
    split_ifs <;> linarith

lemma lindley_congr (n : ℕ) {J J' : ℕ → Fin L → ℝ} (h : ∀ k, 1 ≤ k → J k = J' k) (m : ℕ) :
    lindley n J m = lindley n J' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lindley, lindley, ih, h (m + 1) (Nat.succ_pos m)]

theorem lindley_workload (S : Setting L) (n : ℕ) (hn : 1 ≤ n)
    (β : ControlPath L → EffortPath L) (hβ : β ∈ admissibleStrategies S n)
    (a : ControlPath L) (ha : a ∈ pathSpace S n) (t : ℝ) (ht : 0 ≤ t) :
    |scaledTotalWorkload n a (β a) t - lindley n (fun k => (a (k - 1)).2) ⌊(n : ℝ) * t⌋₊| ≤
      2 / Real.sqrt n := by
  set J : ℕ → Fin L → ℝ := fun k => (a (k - 1)).2 with hJ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  set c := (Real.sqrt n)⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 hs.le
  set ψ : ℝ → ℝ := fun s => (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a s ℓ - s with hψ
  set X : ℝ → ℝ := fun s => Real.sqrt n * ψ s with hX
  -- `X s = S_{⌊ns⌋} + n^{-1/2}(⌊ns⌋ - ns)`
  have hXS : ∀ s : ℝ, X s = Sp n J ⌊(n : ℝ) * s⌋₊ + c * ((⌊(n : ℝ) * s⌋₊ : ℝ) - n * s) := by
    intro s
    have hA : ∑ ℓ, arrivals n a s ℓ = ∑ j ∈ Finset.range ⌊(n : ℝ) * s⌋₊, ∑ ℓ, J (j + 1) ℓ := by
      unfold arrivals
      rw [Finset.sum_comm]
      simp [hJ]
    simp only [hX, hψ, Sp, hA]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hc]
    field_simp
    rw [Real.sq_sqrt hnpos.le]
    ring
  have hXS_le : ∀ s : ℝ, 0 ≤ s → |X s - Sp n J ⌊(n : ℝ) * s⌋₊| ≤ c := by
    intro s hs0
    rw [hXS s]
    have h1 := Nat.floor_le (mul_nonneg hnpos.le hs0)
    have h2 := Nat.lt_floor_add_one ((n : ℝ) * s)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hc0]
    calc c * |(⌊(n : ℝ) * s⌋₊ : ℝ) - n * s| ≤ c * 1 := by
          gcongr; rw [abs_le]; constructor <;> linarith
      _ = c := mul_one c
  have hXj : ∀ j : ℕ, X ((j : ℝ) / n) = Sp n J j := by
    intro j
    have : (n : ℝ) * ((j : ℝ) / n) = j := by field_simp
    rw [hXS, this, Nat.floor_natCast]
    simp
  -- the workload as reflected `X`
  have hW : scaledTotalWorkload n a (β a) t = X t + ⨆ s : Set.Icc (0 : ℝ) t, max (-X s) 0 := by
    have hwc := hβ.2.2.2.1 a ha t ht
    have hG : Real.sqrt n * skorokhodΓ₂ ψ t = ⨆ s : Set.Icc (0 : ℝ) t, max (-X s) 0 := by
      unfold skorokhodΓ₂
      rw [Real.mul_iSup_of_nonneg hs.le]
      congr 1; funext s
      rw [mul_max_of_nonneg _ _ hs.le, mul_zero, hX]
      simp only [mul_neg]
    rw [← hG]
    unfold scaledTotalWorkload scaledWorkload workload scale
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hwc]
    simp only [hX, hψ]
    field_simp
    rw [Real.sq_sqrt hnpos.le]
    ring
  set k := ⌊(n : ℝ) * t⌋₊ with hk
  have hkt : (k : ℝ) ≤ n * t := Nat.floor_le (mul_nonneg hnpos.le ht)
  -- the reflection terms
  have hup : ∀ s : Set.Icc (0 : ℝ) t, max (-X s) 0 ≤ Mx n J k + c := by
    rintro ⟨s, hs0, hst⟩
    have hm : ⌊(n : ℝ) * s⌋₊ ≤ k := Nat.floor_le_floor (by gcongr)
    have h1 := hXS_le s hs0
    have h2 := le_Mx n J hm
    rw [abs_le] at h1
    calc max (-X s) 0 ≤ max (-Sp n J ⌊(n : ℝ) * s⌋₊) 0 + c := by
          apply max_le
          · linarith [le_max_left (-Sp n J ⌊(n : ℝ) * s⌋₊) 0]
          · linarith [le_max_right (-Sp n J ⌊(n : ℝ) * s⌋₊) 0]
      _ ≤ Mx n J k + c := by linarith
  have hbdd : BddAbove (Set.range fun s : Set.Icc (0 : ℝ) t => max (-X s) 0) :=
    ⟨Mx n J k + c, by rintro _ ⟨s, rfl⟩; exact hup s⟩
  have hne : Nonempty (Set.Icc (0 : ℝ) t) := ⟨⟨0, le_rfl, ht⟩⟩
  have hG1 : (⨆ s : Set.Icc (0 : ℝ) t, max (-X s) 0) ≤ Mx n J k + c := ciSup_le hup
  have hG2 : Mx n J k ≤ ⨆ s : Set.Icc (0 : ℝ) t, max (-X s) 0 := by
    apply Finset.sup'_le
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hmem : (j : ℝ) / n ∈ Set.Icc (0 : ℝ) t := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hnpos]
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      linarith
    have := le_ciSup hbdd ⟨(j : ℝ) / n, hmem⟩
    simp only at this
    rw [hXj] at this
    exact this
  have hXt := hXS_le t ht
  rw [hW, lindley_eq, abs_le]
  rw [abs_le] at hXt
  have h2c : 2 / Real.sqrt n = c + c := by rw [hc]; ring
  rw [h2c]
  constructor <;> linarith [hXt.1, hXt.2]

end HighUncertHT.Game.K1

open HighUncertHT.Game in
theorem solution {L : ℕ} (S : Setting L) (n : ℕ) (hn : 1 ≤ n)
    (β : ControlPath L → EffortPath L) (hβ : β ∈ admissibleStrategies S n)
    (a : ControlPath L) (ha : a ∈ pathSpace S n) (t : ℝ) (ht : 0 ≤ t) :
    |scaledTotalWorkload n a (β a) t - lindley n (fun k => (a (k - 1)).2) ⌊(n : ℝ) * t⌋₊| ≤
      2 / Real.sqrt n :=
  K1.lindley_workload S n hn β hβ a ha t ht
