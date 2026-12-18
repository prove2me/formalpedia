-- Prove2me | solution 1 for MixedPB.rebalanced_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:01:25.757488+00:00
-- url     : https://prove2.me/submissions/5d90e1c0-1e8b-42cc-9808-24cf86515a70

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace MixedPB
namespace WFLemma

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem minEnd_unique {π b : Fin n → ℝ} {L L' : ℝ} (h : IsMinimumEndowment π b L)
    (h' : IsMinimumEndowment π b L') : L = L' := by
  obtain ⟨i, hi⟩ := h.2
  obtain ⟨j, hj⟩ := h'.2
  have := h.1 j
  have := h'.1 i
  linarith

theorem wf_eq (I : Instance n P) (α : ℝ) (π b : Fin n → ℝ) (L : ℝ)
    (hb : BudgetProfile I α b) (hmin : IsMinimumEndowment π b L)
    (hmax : ∀ b' L', BudgetProfile I α b' → IsMinimumEndowment π b' L' → L' ≤ L)
    (i : Fin n) (hi : 0 < b i) : π i + b i = L := by
  by_contra hne
  have hgt : L < π i + b i := lt_of_le_of_ne (hmin.1 i) (Ne.symm hne)
  set M := Finset.univ.filter (fun j => π j + b j = L) with hM
  have hMne : M.Nonempty := by
    obtain ⟨j, hj⟩ := hmin.2
    exact ⟨j, by simp [hM, hj]⟩
  have hiM : i ∉ M := by simp [hM, hne]
  have hMc : (0 : ℝ) < M.card := by exact_mod_cast hMne.card_pos
  set δ := min (b i) (π i + b i - L) / 2 with hδ
  have hm1 : min (b i) (π i + b i - L) ≤ b i := min_le_left _ _
  have hm2 : min (b i) (π i + b i - L) ≤ π i + b i - L := min_le_right _ _
  have hm0 : 0 < min (b i) (π i + b i - L) := lt_min hi (by linarith)
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ b i / 2 := by rw [hδ]; linarith
  have hδ2 : δ ≤ (π i + b i - L) / 2 := by rw [hδ]; linarith
  set b' : Fin n → ℝ := fun j =>
    b j - (if j = i then δ else 0) + (if j ∈ M then δ / M.card else 0) with hb'def
  have hsumM : ∑ j, (if j ∈ M then δ / (M.card : ℝ) else 0) = δ := by
    rw [← Finset.sum_filter]
    have : Finset.univ.filter (fun j => j ∈ M) = M := by ext j; simp
    rw [this, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hb' : BudgetProfile I α b' := by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [hb'def, if_neg hiM, ↓reduceIte]
        linarith
      · have := hb.1 j
        simp only [hb'def, if_neg hj]
        split_ifs <;> positivity
    · simp only [hb'def, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hsumM]
      rw [hb.2]
      ring
  have hgtall : ∀ j, L < π j + b' j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [hb'def, if_neg hiM, ↓reduceIte]
      linarith
    · simp only [hb'def, if_neg hj]
      by_cases hjM : j ∈ M
      · rw [if_pos hjM]
        have : π j + b j = L := by simpa [hM] using hjM
        have : 0 < δ / (M.card : ℝ) := by positivity
        linarith
      · rw [if_neg hjM]
        have h1 : π j + b j ≠ L := by simpa [hM] using hjM
        have h2 := hmin.1 j
        have := lt_of_le_of_ne h2 (Ne.symm h1)
        linarith
  have hne' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ _⟩
  set L' := Finset.univ.inf' hne' (fun j => π j + b' j) with hL'
  have hmin' : IsMinimumEndowment π b' L' := by
    refine ⟨fun j => Finset.inf'_le _ (Finset.mem_univ j), ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' hne' (fun j => π j + b' j)
    exact ⟨j, hj.symm⟩
  have hlt : L < L' := (Finset.lt_inf'_iff hne').2 fun j _ => hgtall j
  have := hmax b' L' hb' hmin'
  linarith

end WFLemma
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (π b b' : Fin n → ℝ)
    (h : IsRebalanced I α π b) (h' : IsRebalanced I α π b') : b = b' := by
  obtain ⟨hb, L, hL, hmax⟩ := h
  obtain ⟨hb', L', hL', hmax'⟩ := h'
  have hLL : L = L' := le_antisymm (hmax' b L hb hL) (hmax b' L' hb' hL')
  subst hLL
  have key : ∀ (c : Fin n → ℝ), BudgetProfile I α c → IsMinimumEndowment π c L →
      (∀ b'' L'', BudgetProfile I α b'' → IsMinimumEndowment π b'' L'' → L'' ≤ L) →
      ∀ i, c i = max (L - π i) 0 := by
    intro c hc hcL hcmax i
    by_cases hpos : 0 < c i
    · have := MixedPB.WFLemma.wf_eq I α π c L hc hcL hcmax i hpos
      rw [max_eq_left (by linarith)]
      linarith
    · have h0 : c i = 0 := le_antisymm (not_lt.1 hpos) (hc.1 i)
      have := hcL.1 i
      rw [h0, max_eq_right (by linarith)]
  funext i
  rw [key b hb hL hmax i, key b' hb' hL' hmax' i]
