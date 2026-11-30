-- Prove2me | solution 1 for FranklKupavskii2022.EMC.layer_family_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:06.407133+00:00
-- url     : https://prove2.me/submissions/3522a3a2-b852-4bd2-badc-acab2bbfc16b

import Mathlib
import Definitions.hex_04.hex_dc.Def_FranklKupavskii2022_EMC_matchingNumber
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
import Definitions.hex_0c.hex_5d.Def_FranklKupavskii2022_EMC_layerLP
import Theorems.hex_ce.hex_23.Thm_FranklKupavskii2022_EMC_layer_lp_bound
import Theorems.hex_54.hex_c2.Thm_FranklKupavskii2022_EMC_lp_finite_s_bound
import Theorems.hex_8c.hex_57.Thm_FranklKupavskii2022_EMC_lpBound_le_small
import Theorems.hex_c6.hex_7d.Thm_FranklKupavskii2022_EMC_lpBound_le_mid
import Theorems.hex_75.hex_e8.Thm_FranklKupavskii2022_EMC_lpBound_le_large

open FinsetFamily FranklKupavskii2022.EMC

theorem lpBound_le_all (K : ℕ) (hK : 2 ≤ K) : lpBound K ≤ 399 / 1000 := by
  rcases le_or_gt K 100 with h | h
  · exact lpBound_le_small K (Finset.mem_Icc.mpr ⟨hK, h⟩)
  rcases le_or_gt K 150 with h' | h'
  · exact lpBound_le_mid K (Finset.mem_Icc.mpr ⟨h, h'⟩)
  · exact lpBound_le_large K h'

theorem coeff_sum_eq (m s K : ℕ) (hK : 2 ≤ K) :
    ∑ i ∈ Finset.Ico 1 (K + 1), max 0 (1 - (3 / 4 : ℝ) * ((i : ℝ) + 1) / i) *
        (layerBound m s (K + 1) i : ℝ) =
      ∑ i ∈ Finset.Icc 4 K, ((i : ℝ) - 3) / (4 * i) * (layerBound m s (K + 1) i : ℝ) := by
  have hsplit : Finset.Ico 1 (K + 1) = Finset.Icc 1 3 ∪ Finset.Icc 4 K ∨ K < 3 := by
    by_cases h3 : 3 ≤ K
    · left; ext i; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
    · right; omega
  have hzero : ∀ i : ℕ, i ∈ Finset.Icc 1 3 → max 0 (1 - (3 / 4 : ℝ) * ((i : ℝ) + 1) / i) = 0 := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    apply max_eq_left
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    rw [sub_nonpos, le_div_iff₀ hi0]
    have : (i : ℝ) ≤ 3 := by exact_mod_cast hi.2
    linarith
  have hpos : ∀ i : ℕ, i ∈ Finset.Icc 4 K → max 0 (1 - (3 / 4 : ℝ) * ((i : ℝ) + 1) / i) =
      ((i : ℝ) - 3) / (4 * i) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have e : (1 - (3 / 4 : ℝ) * ((i : ℝ) + 1) / i) = ((i : ℝ) - 3) / (4 * i) := by
      field_simp; ring
    rw [e]; apply max_eq_right
    apply div_nonneg _ (by positivity)
    have : (4 : ℝ) ≤ i := by exact_mod_cast hi.1
    linarith
  rcases hsplit with h | h
  · rw [h, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro a ha hb
      simp only [Finset.mem_Icc] at ha hb; omega)]
    rw [Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, zero_mul]), zero_add]
    exact Finset.sum_congr rfl (fun i hi => by rw [hpos i hi])
  · have hK2 : K = 2 := by omega
    subst hK2
    rw [show Finset.Icc 4 2 = ∅ from rfl, Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hzero i (by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega), zero_mul]

theorem solution :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ, 2 ≤ k → ∀ m : ℕ,
      (1666 / 1000 : ℝ) * s * ((k : ℝ) - 1) - 1 ≤ m → (m : ℝ) ≤ 5 / 3 * s * ((k : ℝ) - 1) →
      ∀ G : Finset (Finset ℕ), G ⊆ (Finset.Icc 1 m).powersetCard k → IsInitial m k G →
      matchingNumber (∂ G) ≤ s →
      ((∂ G).card : ℝ) ≤ (m.choose (k - 1) : ℝ) - ((m - s).choose (k - 1) : ℝ) →
      (G.card : ℝ) ≤ 399 / 1000 * s * (m.choose (k - 1) : ℝ) := by
  obtain ⟨s₁, hs₁⟩ := lp_finite_s_bound
  refine ⟨max s₁ 10, fun s hs k hk m hlo hhi G hG hinit hν hsh => ?_⟩
  have hs1 : s₁ ≤ s := le_trans (le_max_left _ _) hs
  have hs10 : 10 ≤ s := le_trans (le_max_right _ _) hs
  have hs10r : (10 : ℝ) ≤ s := by exact_mod_cast hs10
  have hs0 : (0 : ℝ) ≤ s := by positivity
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · -- k = 2
    have hk2 : k = 2 := by omega
    subst hk2
    have h := layer_lp_bound m 2 s le_rfl (by omega) G hG hinit hν (1 / 2) (by norm_num)
    have hz : ∑ i ∈ Finset.Ico (1:ℕ) 2, max 0 (1 - (1 / 2 : ℝ) * ((i : ℝ) + 1) / i) *
        (layerBound m s 2 i : ℝ) = 0 := by
      rw [show Finset.Ico (1:ℕ) 2 = {1} from rfl, Finset.sum_singleton]
      norm_num
    rw [hz, add_zero] at h
    have hms : s ≤ m := by
      have : (s : ℝ) ≤ m := by push_cast at hlo; linarith
      exact_mod_cast this
    simp only [show 2 - 1 = 1 from rfl, Nat.choose_one_right] at hsh ⊢
    have hc : ((m - s : ℕ) : ℝ) = (m : ℝ) - s := by push_cast [hms]; ring
    rw [hc] at hsh
    push_cast at hlo
    have : (G.card : ℝ) ≤ 1 / 2 * s * s := by
      calc (G.card : ℝ) ≤ 1 / 2 * s * ((∂ G).card : ℝ) := h
        _ ≤ 1 / 2 * s * s := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    nlinarith
  · -- k ≥ 3
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    have hK : 2 ≤ K := by omega
    have hkK : ((K + 1 : ℕ) : ℝ) - 1 = K := by push_cast; ring
    rw [hkK] at hlo hhi
    simp only [Nat.add_sub_cancel] at hsh ⊢
    have h := layer_lp_bound m (K + 1) s (by omega) (by omega) G hG hinit hν (3 / 4) (by norm_num)
    rw [coeff_sum_eq m s K hK] at h
    have h4 := hs₁ s hs1 K hK m hlo hhi
    have hl := lpBound_le_all K hK
    have hC : (0 : ℝ) ≤ s * (m.choose K : ℝ) := by positivity
    have h5 : 3 / 4 * s * ((∂ G).card : ℝ) ≤ 3 / 4 * s * ((m.choose K : ℝ) - ((m - s).choose K : ℝ)) :=
      mul_le_mul_of_nonneg_left hsh (by positivity)
    have h6 : s * (m.choose K : ℝ) * lpBound K ≤ s * (m.choose K : ℝ) * (399 / 1000) :=
      mul_le_mul_of_nonneg_left hl hC
    linarith
