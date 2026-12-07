-- Prove2me | solution 1 for CongestionApproxPNE.gadget_no_approx_pne
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:09:23.418379+00:00
-- url     : https://prove2.me/submissions/58823067-2db3-49ea-b75a-aa6c9d0282e3

import Mathlib
import Definitions.hex_fe.hex_e1.Def_HarksKlimm_Consistency_Game
import Definitions.hex_c3.hex_36.Def_CongestionApproxPNE_IsApproxPNE
import Definitions.hex_b0.hex_db.Def_CongestionApproxPNE_IsPolyGame
import Definitions.hex_26.hex_13.Def_CongestionApproxPNE_ratioOne
import Definitions.hex_7b.hex_f6.Def_CongestionApproxPNE_ratioTwo
import Definitions.hex_e1.hex_f8.Def_CongestionApproxPNE_gadget
import Theorems.hex_39.hex_2d.Thm_CongestionApproxPNE_case_one
import Theorems.hex_9b.hex_3a.Thm_CongestionApproxPNE_case_two

open scoped NNReal

open HarksKlimm.Consistency CongestionApproxPNE

theorem CongestionApproxPNE.gadget_isPolyGame (d n k : ℕ) (w : ℝ≥0) (hw : 0 < w) (β : ℝ)
    (hkd : k ≤ d) (hβ0 : 0 ≤ β) : IsPolyGame d (gadget d n k w hw β) := by
  intro f
  by_cases hf : f = Fin.castAdd (n + 1) 0 ∨ f = Fin.natAdd (n + 1) 0
  · refine ⟨Polynomial.X ^ k, by simpa using hkd, fun j => ?_, fun x => ?_⟩
    · rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num
    · simp only [gadget]; rw [if_pos hf]; simp
  · refine ⟨Polynomial.C β * Polynomial.X ^ d, ?_, fun j => ?_, fun x => ?_⟩
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · rw [Polynomial.coeff_C_mul_X_pow]; split_ifs <;> simp [hβ0]
    · simp only [gadget]; rw [if_neg hf]; simp

/-- Every player of the gadget has a strategy other than the current one. -/
theorem CongestionApproxPNE.gadget_other (d n k : ℕ) (w : ℝ≥0) (hw : 0 < w) (β : ℝ)
    (i : Fin (n + 1)) (u : (gadget d n k w hw β).Strategy i) :
    ∃ t : (gadget d n k w hw β).Strategy i, t ≠ u := by
  by_contra hcon
  push Not at hcon
  by_cases hi : i = 0
  · subst hi
    have hA : Finset.univ.image (Fin.castAdd (n + 1)) ∈ (gadget d n k w hw β).strategies 0 := by
      simp [gadget]
    have hB : Finset.univ.image (Fin.natAdd (n + 1)) ∈ (gadget d n k w hw β).strategies 0 := by
      simp [gadget]
    have h1 := congrArg Subtype.val (hcon ⟨_, hA⟩)
    have h2 := congrArg Subtype.val (hcon ⟨_, hB⟩)
    simp only at h1 h2
    have : Fin.castAdd (n + 1) (0 : Fin (n + 1)) ∈ Finset.univ.image (Fin.natAdd (n + 1)) := by
      rw [h2, ← h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp this
    have := congrArg Fin.val ha
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
    omega
  · have hA : ({Fin.castAdd (n + 1) 0, Fin.natAdd (n + 1) i} : Finset _) ∈
        (gadget d n k w hw β).strategies i := by
      simp [gadget, hi]
    have hB : ({Fin.natAdd (n + 1) 0, Fin.castAdd (n + 1) i} : Finset _) ∈
        (gadget d n k w hw β).strategies i := by
      simp [gadget, hi]
    have h1 := congrArg Subtype.val (hcon ⟨_, hA⟩)
    have h2 := congrArg Subtype.val (hcon ⟨_, hB⟩)
    simp only at h1 h2
    have : Fin.castAdd (n + 1) (0 : Fin (n + 1)) ∈
        ({Fin.natAdd (n + 1) 0, Fin.castAdd (n + 1) i} : Finset (Fin ((n + 1) + (n + 1)))) := by
      rw [h2, ← h1]; exact Finset.mem_insert_self _ _
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
      omega
    · have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_zero] at this
      exact hi (Fin.ext (by rw [Fin.val_zero]; exact this.symm))

theorem solution (d n k : ℕ) (w : ℝ≥0) (hw : 0 < w) (β : ℝ) (hd : 2 ≤ d)
    (hk1 : 1 ≤ k) (hkd : k ≤ d) (hw1 : w ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsPolyGame d (gadget d n k w hw β) ∧
      ∀ α : ℝ, 1 ≤ α → α < ratioOne d n k (w : ℝ) β → α < ratioTwo d n k (w : ℝ) β →
        ∀ s : (gadget d n k w hw β).Profile, ¬ IsApproxPNE (gadget d n k w hw β) α s := by
  refine ⟨gadget_isPolyGame d n k w hw β hkd hβ0, ?_⟩
  intro α hα h1 h2 s hs
  have hwr : (0 : ℝ) ≤ w := w.2
  -- the heavy player's strategy contains a hub
  obtain ⟨h, hh, hheavy⟩ : ∃ h : Fin ((n + 1) + (n + 1)),
      (h = Fin.castAdd (n + 1) 0 ∨ h = Fin.natAdd (n + 1) 0) ∧ h ∈ (s 0).val := by
    have key : ∀ S, S ∈ (gadget d n k w hw β).strategies 0 →
        S = Finset.univ.image (Fin.castAdd (n + 1)) ∨ S = Finset.univ.image (Fin.natAdd (n + 1)) := by
      intro S hS
      simp only [gadget] at hS
      rw [if_pos trivial, Finset.mem_insert, Finset.mem_singleton] at hS
      exact hS
    have hm := key _ (s 0).2
    rcases hm with hm | hm
    · exact ⟨_, Or.inl rfl, by rw [hm]; simp⟩
    · exact ⟨_, Or.inr rfl, by rw [hm]; simp⟩
  by_cases hsh : ∃ i : Fin (n + 1), i ≠ 0 ∧ h ∈ (s i).val
  · obtain ⟨i, hi, hshare⟩ := hsh
    obtain ⟨hlo, hup⟩ := case_two d n k w hw β hd hk1 hkd hw1 hβ0 hβ1 s h hh i hi hheavy hshare
    obtain ⟨t, ht⟩ := gadget_other d n k w hw β i (s i)
    have hc := hs i t
    have hup' := hup t ht
    have hnum : (1 : ℝ) ≤ (1 + (w : ℝ)) ^ k + β * (w : ℝ) ^ d := by
      have : (1 : ℝ) ≤ (1 + (w : ℝ)) ^ k := one_le_pow₀ (by linarith)
      have : 0 ≤ β * (w : ℝ) ^ d := mul_nonneg hβ0 (pow_nonneg hwr _)
      linarith
    have hden : 0 ≤ ((n : ℝ) * (w : ℝ)) ^ k + β * (1 + (w : ℝ)) ^ d := by positivity
    have hchain : (1 + (w : ℝ)) ^ k + β * (w : ℝ) ^ d ≤
        α * (((n : ℝ) * (w : ℝ)) ^ k + β * (1 + (w : ℝ)) ^ d) :=
      hlo.trans (hc.trans (mul_le_mul_of_nonneg_left hup' (by linarith)))
    rcases hden.lt_or_eq with hpos | hzero
    · unfold ratioTwo at h2
      linarith [(lt_div_iff₀ hpos).mp h2]
    · rw [← hzero] at hchain; linarith
  · push Not at hsh
    obtain ⟨hcost, hdev⟩ := case_one d n k w hw β hd hk1 hkd hw1 hβ0 hβ1 s h hh hheavy hsh
    obtain ⟨t, ht⟩ := gadget_other d n k w hw β 0 (s 0)
    have hc := hs 0 t
    rw [hcost, hdev t ht] at hc
    have hpos : 0 < (1 + (n : ℝ) * (w : ℝ)) ^ k + (n : ℝ) * β := by
      have : (1 : ℝ) ≤ (1 + (n : ℝ) * (w : ℝ)) ^ k := one_le_pow₀ (by nlinarith [n.cast_nonneg (α := ℝ)])
      have : 0 ≤ (n : ℝ) * β := mul_nonneg n.cast_nonneg hβ0
      linarith
    unfold ratioOne at h1
    linarith [(lt_div_iff₀ hpos).mp h1]
