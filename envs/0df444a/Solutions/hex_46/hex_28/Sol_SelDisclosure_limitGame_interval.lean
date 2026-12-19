-- Prove2me | solution 1 for SelDisclosure.limitGame_interval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:39:08.548883+00:00
-- url     : https://prove2.me/submissions/1b6dc55f-56d6-457f-a464-076ed616a4a9

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_64.hex_54.Def_SelDisclosure_IsLimitGame
import Definitions.hex_92.hex_ac.Def_SelDisclosure_finWeight

open MeasureTheory Finset

namespace CDF
open SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- The CDF of the data mass in state `j`. -/
noncomputable def Gc (G : Game J D) (j : Fin J) (x : ℝ) : ℝ := ∫ t in Set.Iic x, G.g j t

lemma bound (G : Game J D) (hG : MainTextData G) (j : Fin J) :
    ∃ M, 0 ≤ M ∧ ∀ x, G.g j x ≤ M := by
  obtain ⟨g, hgk, hgc, -, -⟩ := hG
  obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image hgc : BddAbove (g '' Set.Icc 0 1))
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · rw [hgk j]; exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [G.g_support j x hx]; exact le_max_right _ _

lemma Gc_sub (G : Game J D) (j : Fin J) (x y : ℝ) :
    Gc G j y - Gc G j x = ∫ t in x..y, G.g j t :=
  intervalIntegral.integral_Iic_sub_Iic (G.g_integrable j).integrableOn
    (G.g_integrable j).integrableOn

lemma Gc_lip (G : Game J D) (j : Fin J) {M : ℝ} (hM : ∀ x, G.g j x ≤ M) {x y : ℝ}
    (hxy : x ≤ y) : 0 ≤ Gc G j y - Gc G j x ∧ Gc G j y - Gc G j x ≤ M * (y - x) := by
  rw [Gc_sub]
  constructor
  · exact intervalIntegral.integral_nonneg hxy fun t _ => G.g_nonneg j t
  · calc ∫ t in x..y, G.g j t ≤ ∫ t in x..y, M :=
          intervalIntegral.integral_mono_on hxy (G.g_integrable j).intervalIntegrable
            intervalIntegrable_const fun t _ => hM t
      _ = M * (y - x) := by simp; ring

lemma Gc_neg (G : Game J D) (j : Fin J) {x : ℝ} (hx : x < 0) : Gc G j x = 0 := by
  unfold Gc
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  exact G.g_support j t fun h => by linarith [h.1, Set.mem_Iic.mp ht]

lemma Gc_one (G : Game J D) (j : Fin J) {x : ℝ} (hx : 1 ≤ x) : Gc G j x = 1 := by
  unfold Gc
  have h := integral_add_compl (μ := volume) (measurableSet_Iic (a := x)) (G.g_integrable j)
  have h0 : ∫ t in (Set.Iic x)ᶜ, G.g j t = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at ht
    exact G.g_support j t fun h => by linarith [h.2]
  rw [h0, add_zero, G.g_total] at h
  exact h

/-- Empirical CDF of the data fraction `n / N`. -/
noncomputable def F (GN : ℕ → ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (range (N + 1)).filter (fun n : ℕ => (n : ℝ) / N ≤ x), GN N n

lemma F_approx (G : Game J D) (hG : MainTextData G) (GN : ℕ → ℕ → ℝ)
    (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N)) (hlim : IsLimitGame G GN) (j : Fin J)
    {M : ℝ} (hM : ∀ x, G.g j x ≤ M) (hM0 : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ N → ∀ x, |F GN N x - Gc G j x| < ε + M / N := by
  obtain ⟨N₀, hN₀⟩ := hlim ε hε
  refine ⟨N₀, fun N hN hN1 x => ?_⟩
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  have hMN : 0 ≤ M / N := div_nonneg hM0 hNpos.le
  rcases lt_or_ge x 0 with hx | hx
  · have : (range (N + 1)).filter (fun n : ℕ => (n : ℝ) / N ≤ x) = ∅ := by
      ext n; simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_le]
      intro _; exact lt_of_lt_of_le hx (by positivity)
    rw [F, this, sum_empty, Gc_neg G j hx]; simp; linarith
  rcases le_or_gt 1 x with hx1 | hx1
  · have : (range (N + 1)).filter (fun n : ℕ => (n : ℝ) / N ≤ x) = range (N + 1) := by
      apply filter_true_of_mem
      intro n hn
      have : (n:ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hn)
      rw [div_le_iff₀ hNpos]; nlinarith
    rw [F, this, (hGN N hN1).2.2, Gc_one G j hx1]; simp; linarith
  · set n₀ := ⌊x * N⌋₊ with hn₀
    have hfl := Nat.floor_le (mul_nonneg hx hNpos.le)
    have hlt := Nat.lt_floor_add_one (x * N)
    rw [← hn₀] at hfl hlt
    have hn₀N : n₀ ≤ N := by
      have : (n₀:ℝ) < N := by nlinarith
      exact_mod_cast this.le
    have hset : (range (N + 1)).filter (fun n : ℕ => (n : ℝ) / N ≤ x) = range (n₀ + 1) := by
      ext n
      simp only [mem_filter, mem_range]
      rw [div_le_iff₀ hNpos, Nat.lt_succ_iff, ← Nat.le_floor_iff (mul_nonneg hx hNpos.le)]
      constructor
      · rintro ⟨-, h⟩; omega
      · intro h; exact ⟨by omega, by omega⟩
    have h1 := hN₀ N hN j n₀ hn₀N
    have h2 := Gc_lip G j hM (show (n₀:ℝ) / N ≤ x by rw [div_le_iff₀ hNpos]; exact hfl)
    have h3 : x - n₀ / N ≤ 1 / N := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]; linarith
    rw [F, hset]
    unfold Gc at h2 ⊢
    rw [abs_lt] at h1 ⊢
    have h4 : M * (x - n₀ / N) ≤ M / N := by
      calc M * (x - n₀ / N) ≤ M * (1 / N) := mul_le_mul_of_nonneg_left h3 hM0
        _ = M / N := by ring
    constructor <;> nlinarith [h2.1, h2.2]

end CDF

open SelDisclosure in
theorem solution {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (GN : ℕ → ℕ → ℝ) (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N)) (hlim : IsLimitGame G GN)
    (j : Fin J) (γ : ℝ) (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p q : ℝ, p ≤ q →
      |∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => p < (n : ℝ) / N ∧ (n : ℝ) / N ≤ q),
          GN N n - ∫ x in p..q, G.g j x| < γ := by
  obtain ⟨M, hM0, hM⟩ := CDF.bound G hG j
  obtain ⟨N₀, hN₀⟩ := CDF.F_approx G hG GN hGN hlim j hM hM0 (show 0 < γ / 4 by linarith)
  refine ⟨max (max N₀ 1) (⌈4 * M / γ⌉₊ + 1), fun N hN p q hpq => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  have hMN : M / N < γ / 4 := by
    have hc := Nat.le_ceil (4 * M / γ)
    have : (⌈4 * M / γ⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
    rw [div_lt_iff₀ hNpos]
    rw [div_le_iff₀ hγ] at hc
    nlinarith
  have hsplit : ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => p < (n : ℝ) / N ∧ (n : ℝ) / N ≤ q),
      GN N n = CDF.F GN N q - CDF.F GN N p := by
    unfold CDF.F
    rw [eq_sub_iff_add_eq, ← Finset.sum_union]
    · congr 1
      ext n
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h3⟩
        · exact ⟨h1, h2.trans hpq⟩
      · rintro ⟨h1, h2⟩
        by_cases h : (n:ℝ) / N ≤ p
        · exact Or.inr ⟨h1, h⟩
        · exact Or.inl ⟨h1, not_le.mp h, h2⟩
    · rw [Finset.disjoint_filter]
      intro n _ h1 h2
      linarith [h1.1]
  have hNN := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have e1 := hN₀ N hNN hN1 q
  have e2 := hN₀ N hNN hN1 p
  rw [hsplit, ← CDF.Gc_sub]
  rw [abs_lt] at e1 e2 ⊢
  constructor <;> linarith
