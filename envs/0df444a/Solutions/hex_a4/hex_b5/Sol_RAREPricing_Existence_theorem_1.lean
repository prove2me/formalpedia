-- Prove2me | solution 1 for RAREPricing.Existence.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:18:39.433057+00:00
-- url     : https://prove2.me/submissions/476c2bbb-9fa7-4fdf-9222-d8bc7092483d

import Mathlib
import Definitions.hex_b1.hex_bc.Def_RAREPricing_Existence_Model
import Theorems.hex_13.hex_23.Thm_RAREPricing_Existence_lemma_4
import Theorems.hex_cd.hex_4e.Thm_RAREPricing_Existence_lemma_7
import Theorems.hex_67.hex_fe.Thm_RAREPricing_Existence_observation_2
import Theorems.hex_75.hex_4b.Thm_RAREPricing_Existence_observation_3
import Theorems.hex_9b.hex_d4.Thm_RAREPricing_Existence_observation_4

section
namespace RAREPricing.Dev.Thm1

open RAREPricing.Existence

variable {n m : ℕ}

lemma bmin_le (M : Market n m) (i : Fin n) : M.bmin ≤ M.b i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma bmin_pos (M : Market n m) : 0 < M.bmin := by
  unfold Market.bmin
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (⟨⟨0, M.one_le_n⟩, Finset.mem_univ _⟩ :
    (Finset.univ : Finset (Fin n)).Nonempty) M.b
  rw [hi]; exact M.b_pos i

lemma B_pos (M : Market n m) : 0 < M.totalBudget := by
  unfold Market.totalBudget
  exact Finset.sum_pos (fun i _ => M.b_pos i) ⟨⟨0, M.one_le_n⟩, Finset.mem_univ _⟩

lemma nu_pos (M : Market n m) (s : Setting) : 0 < nu M s := by
  cases s
  · simp [nu]
  · have := M.one_le_n
    simp only [nu]; exact_mod_cast this

lemma beta_pos (M : Market n m) (s : Setting) : 0 < beta M s := by
  cases s
  · exact B_pos M
  · exact bmin_pos M

lemma nu_beta_le (M : Market n m) (s : Setting) : nu M s * beta M s ≤ M.totalBudget := by
  cases s
  · simp [nu, beta]
  · simp only [nu, beta, Market.totalBudget]
    have : ∑ _i : Fin n, M.bmin ≤ ∑ i, M.b i := Finset.sum_le_sum (fun i _ => bmin_le M i)
    simpa using this

lemma beta_le_B (M : Market n m) (s : Setting) : beta M s ≤ M.totalBudget := by
  have h1 := nu_beta_le M s
  have h2 := nu_pos M s
  have h3 : 1 ≤ nu M s := by
    cases s
    · simp [nu]
    · have := M.one_le_n
      simp only [nu]; exact_mod_cast this
  have := beta_pos M s
  nlinarith

lemma kappa_mul (M : Market n m) (s : Setting) :
    kappa M s * (nu M s * beta M s) = M.totalBudget := by
  unfold kappa
  have := (mul_pos (nu_pos M s) (beta_pos M s)).ne'
  rw [div_mul_cancel₀ _ this]

lemma one_le_kappa (M : Market n m) (s : Setting) : 1 ≤ kappa M s := by
  unfold kappa
  rw [one_le_div (mul_pos (nu_pos M s) (beta_pos M s))]
  exact nu_beta_le M s

lemma totalRevA_eq (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p : Fin m → ℝ) (hp : p ∈ scaledSimplex m (beta M s)) :
    totalRevA A p = nu M s * beta M s := by
  have hp0 : 0 ≤ p := fun j => hp.1 j
  have h := (observation_4 M s p hp0 (A p) (hA p hp0)).2.1 (by rw [hp.2])
  unfold totalRevA totalRevenue
  have : ∀ j, revenue p (A p) j = nu M s * p j := h.2
  simp_rw [this]
  rw [← Finset.mul_sum, hp.2]

lemma revA_eq (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p : Fin m → ℝ) (hp : p ∈ scaledSimplex m (beta M s)) (j : Fin m) :
    revA A j p = nu M s * p j := by
  have hp0 : 0 ≤ p := fun j => hp.1 j
  exact ((observation_4 M s p hp0 (A p) (hA p hp0)).2.1 (by rw [hp.2])).2 j

lemma revA_le (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p : Fin m → ℝ) (hp : 0 ≤ p) (j : Fin m) :
    revA A j p ≤ nu M s * p j :=
  (observation_4 M s p hp (A p) (hA p hp)).1 j

lemma revA_eq_of_sum_le (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p : Fin m → ℝ) (hp : 0 ≤ p) (hsum : ∑ j, p j ≤ beta M s) (j : Fin m) :
    revA A j p = nu M s * p j :=
  ((observation_4 M s p hp (A p) (hA p hp)).2.1 hsum).2 j

lemma totalRevA_le_B (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (q : Fin m → ℝ) (hq : 0 ≤ q) : totalRevA A q ≤ M.totalBudget :=
  (observation_2 M q hq).2.2.2 s (A q) (hA q hq)

/-- shares equal `p k / β` with `p` in the simplex gives revenue formula. -/
lemma rev_of_shares (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (p : Fin m → ℝ) (hp : p ∈ scaledSimplex m (beta M s)) (q : Fin m → ℝ)
    (h : ∀ k, revA A k q / totalRevA A q = p k / beta M s) (k : Fin m) :
    revA A k q = p k / beta M s * totalRevA A q := by
  have hβ := beta_pos M s
  have hne : totalRevA A q ≠ 0 := by
    intro h0
    have : ∑ k, p k / beta M s = 0 := by
      rw [← Finset.sum_congr rfl (fun k _ => h k)]
      simp [h0]
    rw [← Finset.sum_div, hp.2, div_self hβ.ne'] at this
    exact one_ne_zero this
  rw [← h k]; field_simp

end RAREPricing.Dev.Thm1

namespace RAREPricing.Existence

open RAREPricing.Dev.Thm1

theorem chk_theorem_1 {n m : ℕ} (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsContinuousAllocationRule M s A)
    (ρ σ L : Fin m → ℝ) (hsec : ∀ k, IsSecurityPair M s k (ρ k) (σ k))
    (hover : ∀ k, IsOverpricingBound M s k (ρ k) (σ k) (L k)) :
    ∃ p ∈ scaledSimplex m (beta M s), (∀ j, beta M s * ρ j / M.totalBudget ≤ p j) ∧
      ∀ j : Fin m, ∀ qj : ℝ, 0 ≤ qj →
        ∃ r : Fin m → ℝ, (∀ k, k ≠ j → p k ≤ r k ∧ r k ≤ L k) ∧
          (revA A j (Function.update r j qj) ≤ kappa M s * (nu M s * p j) ∧
            kappa M s * (nu M s * p j) = kappa M s * revA A j p) ∧
          ∀ k, k ≠ j → nu M s * p k ≤ revA A k (Function.update r j qj) ∧
            revA A k (Function.update p j qj) ≤ nu M s * p k := by
  have hAr := hA.1
  have hβ := beta_pos M s
  have hB := B_pos M
  have hν := nu_pos M s
  have hκ1 := one_le_kappa M s
  have hκm := kappa_mul M s
  have hLB : ∀ j, M.totalBudget ≤ L j := fun j => (le_max_left _ _).trans (hover j).1
  have hLβ : ∀ j, beta M s ≤ L j := fun j => (beta_le_B M s).trans (hLB j)
  obtain ⟨p, hp, hlem⟩ := lemma_4 M s A hA L hLβ
  have hp0 : 0 ≤ p := fun j => hp.1 j
  have hpβ : ∀ j, p j ≤ beta M s := by
    intro j
    rw [← hp.2]
    exact Finset.single_le_sum (fun k _ => hp.1 k) (Finset.mem_univ j)
  -- lower bound
  have hlow : ∀ j, beta M s * ρ j / M.totalBudget ≤ p j := by
    intro j
    by_contra hcon
    push Not at hcon
    obtain ⟨hρ, hσ, hsecj⟩ := hsec j
    have h1 : beta M s * ρ j / M.totalBudget ≤ σ j := by
      calc beta M s * ρ j / M.totalBudget = ρ j / (kappa M s * nu M s) := by
            rw [← hκm]; field_simp
        _ ≤ ρ j / nu M s := by
            apply div_le_div_of_nonneg_left hρ.le hν
            nlinarith
        _ ≤ σ j := hσ
    have hσpos : 0 < σ j := lt_of_lt_of_le (div_pos hρ hν) hσ
    have hσL : σ j ≤ L j := (le_max_right _ _).trans (hover j).1
    obtain ⟨r, hr, hshare⟩ := hlem j (σ j) (by linarith) hσL
    have hrnn : ∀ k, k ≠ j → 0 ≤ r k := fun k hk => (hp.1 k).trans (hr k hk).1
    have hq0 : 0 ≤ Function.update r j (σ j) := by
      intro k
      by_cases hk : k = j
      · subst hk; simp only [Function.update_self]; exact hσpos.le
      · simp only [Function.update_of_ne hk]; exact hrnn k hk
    have hsecq := hsecj r hrnn (A _) (hAr _ hq0)
    have hrev := rev_of_shares M s A p hp _ hshare j
    have hle := totalRevA_le_B M s A hAr _ hq0
    have : ρ j ≤ p j / beta M s * M.totalBudget := by
      calc ρ j ≤ _ := hsecq
        _ = p j / beta M s * totalRevA A _ := hrev
        _ ≤ _ := by gcongr; exact div_nonneg (hp0 j) hβ.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ] at this
    rw [lt_div_iff₀ hB] at hcon
    nlinarith
  refine ⟨p, hp, hlow, ?_⟩
  intro j qj hqj
  have hRj := revA_eq M s A hAr p hp j
  have hkey : kappa M s * (nu M s * p j) = kappa M s * revA A j p := by rw [hRj]
  rcases lt_or_ge qj (p j) with h2 | h2
  · -- case 2
    refine ⟨p, fun k hk => ⟨le_rfl, (hpβ k).trans (hLβ k)⟩, ⟨?_, hkey⟩, ?_⟩
    · have hup : 0 ≤ Function.update p j qj := by
        intro k; by_cases hk : k = j
        · subst hk; simpa using hqj
        · simpa [Function.update_of_ne hk] using hp0 k
      have := revA_le M s A hAr _ hup j
      simp only [Function.update_self] at this
      have hpj := hp0 j
      have e1 : 0 ≤ (kappa M s - 1) * (nu M s * p j) := mul_nonneg (by linarith) (mul_nonneg hν.le hpj)
      have e2 : nu M s * qj ≤ nu M s * p j := by gcongr
      linarith
    · intro k hk
      have hup : 0 ≤ Function.update p j qj := by
        intro k; by_cases hk : k = j
        · subst hk; simpa using hqj
        · simpa [Function.update_of_ne hk] using hp0 k
      have hsum : ∑ i, Function.update p j qj i ≤ beta M s := by
        rw [← hp.2]
        exact Finset.sum_le_sum (fun i _ => by
          by_cases hi : i = j
          · subst hi; simp; exact h2.le
          · simp [Function.update_of_ne hi])
      have := revA_eq_of_sum_le M s A hAr _ hup hsum k
      simp only [Function.update_of_ne hk] at this
      rw [this]
      exact ⟨le_rfl, le_rfl⟩
  · rcases le_or_gt qj (L j) with h3 | h3
    · -- case 1
      obtain ⟨r, hr, hshare⟩ := hlem j qj h2 h3
      have hrnn : ∀ k, k ≠ j → 0 ≤ r k := fun k hk => (hp.1 k).trans (hr k hk).1
      have hq0 : 0 ≤ Function.update r j qj := by
        intro k
        by_cases hk : k = j
        · subst hk; simp only [Function.update_self]; exact (hp0 k).trans h2
        · simp only [Function.update_of_ne hk]; exact hrnn k hk
      have hge : ∑ i, p i ≤ ∑ i, Function.update r j qj i := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i = j
        · subst hi; simpa using h2
        · simp only [Function.update_of_ne hi]; exact (hr i hi).1
      have hup : 0 ≤ Function.update p j qj := by
        intro k; by_cases hk : k = j
        · subst hk; simpa using hqj
        · simpa [Function.update_of_ne hk] using hp0 k
      have hobs3 := observation_3 M s p _ hp0 hq0 hge (A p) (hAr p hp0) (A _) (hAr _ hq0)
      have htp : totalRevA A p = nu M s * beta M s := totalRevA_eq M s A hAr p hp
      have hle := totalRevA_le_B M s A hAr _ hq0
      refine ⟨r, hr, ⟨?_, hkey⟩, ?_⟩
      · rw [rev_of_shares M s A p hp _ hshare j]
        calc p j / beta M s * totalRevA A _ ≤ p j / beta M s * M.totalBudget := by
              gcongr; exact div_nonneg (hp0 j) hβ.le
          _ = kappa M s * (nu M s * p j) := by
              rw [← hκm]; field_simp
      · intro k hk
        constructor
        · rw [rev_of_shares M s A p hp _ hshare k]
          have : totalRevA A p ≤ totalRevA A (Function.update r j qj) := hobs3
          rw [htp] at this
          calc nu M s * p k = p k / beta M s * (nu M s * beta M s) := by field_simp
            _ ≤ _ := by gcongr; exact div_nonneg (hp0 k) hβ.le
        · have := revA_le M s A hAr _ hup k
          simpa [Function.update_of_ne hk] using this
    · -- case 3
      obtain ⟨r, hr, h1, h2'⟩ := lemma_7 M s A hA ρ σ L hsec hover p hp j (hlow j) qj h3
      have hup : 0 ≤ Function.update p j qj := by
        intro k; by_cases hk : k = j
        · subst hk; simpa using hqj
        · simpa [Function.update_of_ne hk] using hp0 k
      refine ⟨r, fun k hk => ⟨(hr k hk).1, (hr k hk).2.trans (hLB k)⟩, ⟨?_, hkey⟩, ?_⟩
      · have hpj := hp0 j
        have e1 : 0 ≤ (kappa M s - 1) * (nu M s * p j) := mul_nonneg (by linarith) (mul_nonneg hν.le hpj)
        linarith
      · intro k hk
        refine ⟨h2' k hk, ?_⟩
        have := revA_le M s A hAr _ hup k
        simpa [Function.update_of_ne hk] using this

end RAREPricing.Existence
end

theorem solution : type_of% @RAREPricing.Existence.chk_theorem_1 := @RAREPricing.Existence.chk_theorem_1
