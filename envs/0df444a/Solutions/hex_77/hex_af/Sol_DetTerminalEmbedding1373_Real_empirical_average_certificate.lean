-- Prove2me | solution 1 for DetTerminalEmbedding1373.Real.empirical_average_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T17:22:53.491119+00:00
-- url     : https://prove2.me/submissions/30327855-22bc-41e6-8c92-8d7eea18ef22

import Definitions.hex_b6.hex_54.Def_DetTerminalEmbedding1373_Real_potential

set_option autoImplicit false
open scoped ENNReal

namespace DetTerminalEmbedding1373.Real

private lemma euclid_norm_sq_eq_sum_sq {k : ℕ} (v : E k) :
    ‖v‖ ^ 2 = ∑ c : Fin k, (v c) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma sum_prod_weight_mul_one {ι : Type*} [Fintype ι] {s : ℕ}
    (p : ι → ℝ) (hp : ∑ i : ι, p i = 1) (g : ι → ℝ) (r₀ : Fin s) :
    ∑ f : Fin s → ι, (∏ r : Fin s, p (f r)) * g (f r₀) = ∑ i : ι, p i * g i := by
  have hterm : ∀ f : Fin s → ι,
      (∏ r : Fin s, p (f r)) * g (f r₀) =
      ∏ r : Fin s, (if r = r₀ then p (f r) * g (f r) else p (f r)) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun r => p (f r)) (Finset.mem_univ r₀)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun r => if r = r₀ then p (f r) * g (f r) else p (f r)) (Finset.mem_univ r₀)]
    simp only [↓reduceIte]
    have hrest :
        ∏ r ∈ Finset.univ.erase r₀, (if r = r₀ then p (f r) * g (f r) else p (f r)) =
        ∏ r ∈ Finset.univ.erase r₀, p (f r) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [if_neg (Finset.ne_of_mem_erase hr)]
    rw [hrest]; ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (r : Fin s) (i : ι) => if r = r₀ then p i * g i else p i)]
  rw [Finset.prod_eq_single r₀]
  · simp
  · intro r _ hr
    simp [hr, hp]
  · intro h; exact (h (Finset.mem_univ r₀)).elim

private lemma sum_prod_weight_mul_two {ι : Type*} [Fintype ι] {s : ℕ}
    (p : ι → ℝ) (hp : ∑ i : ι, p i = 1) (g₁ g₂ : ι → ℝ) {r₁ r₂ : Fin s} (hne : r₁ ≠ r₂) :
    ∑ f : Fin s → ι, (∏ r : Fin s, p (f r)) * (g₁ (f r₁) * g₂ (f r₂)) =
      (∑ i : ι, p i * g₁ i) * (∑ i : ι, p i * g₂ i) := by
  let F : Fin s → ι → ℝ := fun r i =>
    if r = r₁ then p i * g₁ i else if r = r₂ then p i * g₂ i else p i
  have hterm : ∀ f : Fin s → ι,
      (∏ r : Fin s, p (f r)) * (g₁ (f r₁) * g₂ (f r₂)) = ∏ r : Fin s, F r (f r) := by
    intro f
    have hmem2 : r₂ ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun r => F r (f r)) (Finset.mem_univ r₁)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase r₁) (fun r => F r (f r)) hmem2]
    rw [← Finset.mul_prod_erase Finset.univ (fun r => p (f r)) (Finset.mem_univ r₁)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase r₁) (fun r => p (f r)) hmem2]
    have h1 : F r₁ (f r₁) = p (f r₁) * g₁ (f r₁) := by simp [F]
    have h2 : F r₂ (f r₂) = p (f r₂) * g₂ (f r₂) := by simp [F, hne.symm]
    have hrest :
        ∏ r ∈ (Finset.univ.erase r₁).erase r₂, F r (f r) =
        ∏ r ∈ (Finset.univ.erase r₁).erase r₂, p (f r) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hr2 : r ≠ r₂ := Finset.ne_of_mem_erase hr
      have hr1 : r ≠ r₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      simp [F, hr1, hr2]
    rw [h1, h2, hrest]; ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum F]
  have hmem2 : r₂ ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase r₁) _ hmem2]
  have h1 : ∑ i : ι, F r₁ i = ∑ i : ι, p i * g₁ i := by simp [F]
  have h2 : ∑ i : ι, F r₂ i = ∑ i : ι, p i * g₂ i := by simp [F, hne.symm]
  have hrest : ∏ r ∈ (Finset.univ.erase r₁).erase r₂, ∑ i : ι, F r i = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    have hr2 : r ≠ r₂ := Finset.ne_of_mem_erase hr
    have hr1 : r ≠ r₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
    simp [F, hr1, hr2, hp]
  rw [h1, h2, hrest, mul_one]

private lemma expected_norm_sq_empirical {ι : Type*} [Fintype ι] {d k : ℕ}
    (p : ι → ℝ) (hp : ∑ i : ι, p i = 1) (y : ι → E d)
    (T : E d →ₗ[ℝ] E k) {s : ℕ} (hs : 0 < s) :
    ∑ f : Fin s → ι, (∏ r : Fin s, p (f r)) * ‖T ((s : ℝ)⁻¹ • ∑ r : Fin s, y (f r))‖ ^ 2 =
      (s : ℝ)⁻¹ * (∑ i : ι, p i * ‖T (y i)‖ ^ 2) +
      ((s : ℝ) - 1) / (s : ℝ) * ‖T (∑ i : ι, p i • y i)‖ ^ 2 := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  have hexpand : ∀ f : Fin s → ι,
      ‖T ((s : ℝ)⁻¹ • ∑ r : Fin s, y (f r))‖ ^ 2 =
      (s : ℝ)⁻¹ ^ 2 * ∑ c : Fin k, ∑ r₁ : Fin s, ∑ r₂ : Fin s,
        (T (y (f r₁))) c * (T (y (f r₂))) c := by
    intro f
    rw [map_smul, map_sum, euclid_norm_sq_eq_sum_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsum_c : ((s : ℝ)⁻¹ • ∑ r : Fin s, T (y (f r))) c =
        (s : ℝ)⁻¹ * ∑ r : Fin s, (T (y (f r))) c := by
      rw [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum_c, mul_pow, sq (∑ r : Fin s, (T (y (f r))) c), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hexpand]
  calc
    ∑ f : Fin s → ι, (∏ r : Fin s, p (f r)) *
        ((s : ℝ)⁻¹ ^ 2 * ∑ c : Fin k, ∑ r₁ : Fin s, ∑ r₂ : Fin s,
          (T (y (f r₁))) c * (T (y (f r₂))) c)
      = (s : ℝ)⁻¹ ^ 2 * ∑ c : Fin k, ∑ r₁ : Fin s, ∑ r₂ : Fin s,
          ∑ f : Fin s → ι, (∏ r : Fin s, p (f r)) *
            ((T (y (f r₁))) c * (T (y (f r₂))) c) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          refine Finset.sum_congr rfl fun f _ => by ring
    _ = (s : ℝ)⁻¹ ^ 2 * ∑ c : Fin k, ∑ r₁ : Fin s, ∑ r₂ : Fin s,
          (if r₁ = r₂ then ∑ i : ι, p i * ((T (y i)) c) ^ 2
           else (∑ i : ι, p i * (T (y i)) c) ^ 2) := by
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          by_cases h : r₁ = r₂
          · subst h
            simp only [↓reduceIte, ← sq]
            exact sum_prod_weight_mul_one p hp (fun i => ((T (y i)) c) ^ 2) r₁
          · simp only [h, ↓reduceIte, sq]
            exact sum_prod_weight_mul_two p hp (fun i => (T (y i)) c) (fun i => (T (y i)) c) h
    _ = (s : ℝ)⁻¹ ^ 2 * ∑ c : Fin k,
          ((s : ℝ) * (∑ i : ι, p i * ((T (y i)) c) ^ 2) +
           ((s : ℝ) * ((s : ℝ) - 1)) * (∑ i : ι, p i * (T (y i)) c) ^ 2) := by
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          have hinner : ∀ r₁ : Fin s,
              (∑ r₂ : Fin s,
                if r₁ = r₂ then ∑ i : ι, p i * ((T (y i)) c) ^ 2
                else (∑ i : ι, p i * (T (y i)) c) ^ 2) =
              (∑ i : ι, p i * ((T (y i)) c) ^ 2) +
              ((s : ℝ) - 1) * (∑ i : ι, p i * (T (y i)) c) ^ 2 := by
            intro r₁
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁)]
            simp only [↓reduceIte]
            congr 1
            have hrest :
                ∑ r₂ ∈ Finset.univ.erase r₁,
                  (if r₁ = r₂ then ∑ i : ι, p i * ((T (y i)) c) ^ 2
                   else (∑ i : ι, p i * (T (y i)) c) ^ 2) =
                ∑ _r₂ ∈ Finset.univ.erase r₁, (∑ i : ι, p i * (T (y i)) c) ^ 2 := by
              refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
              rw [if_neg (Finset.ne_of_mem_erase hr₂).symm]
            rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r₁),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hs, Nat.cast_one]
          simp_rw [hinner]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
          ring
    _ = (s : ℝ)⁻¹ * (∑ i : ι, p i * ‖T (y i)‖ ^ 2) +
        ((s : ℝ) - 1) / (s : ℝ) * ‖T (∑ i : ι, p i • y i)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, mul_add]
          congr 1
          · rw [← Finset.mul_sum]
            have hcoeff : (s : ℝ)⁻¹ ^ 2 * (s : ℝ) = (s : ℝ)⁻¹ := by
              field_simp [hs0]
            rw [← mul_assoc, hcoeff]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [euclid_norm_sq_eq_sum_sq, Finset.mul_sum]
          · rw [← Finset.mul_sum]
            have hcoeff : (s : ℝ)⁻¹ ^ 2 * ((s : ℝ) * ((s : ℝ) - 1)) = ((s : ℝ) - 1) / (s : ℝ) := by
              field_simp [hs0]
            rw [← mul_assoc, hcoeff]
            congr 1
            rw [euclid_norm_sq_eq_sum_sq]
            refine Finset.sum_congr rfl fun c _ => ?_
            congr 1
            rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, PiLp.smul_apply, smul_eq_mul]

private lemma tolerance_mono {η : ℝ} (hη : 0 < η) (S : ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    tolerance η S s₁ ≤ tolerance η S s₂ := by
  unfold tolerance
  gcongr

private lemma tolerance_le_sqrt {η : ℝ} (S s : ℕ) :
    tolerance η S s ≤ η * Real.sqrt (s : ℝ) / 8 := by
  unfold tolerance
  exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)

private lemma tolerance_le_S {η : ℝ} (S s : ℕ) :
    tolerance η S s ≤ η ^ 2 * (S : ℝ) / 8 := by
  unfold tolerance
  exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

private lemma tolerance_nonneg {η : ℝ} (hη : 0 < η) (S s : ℕ) :
    0 ≤ tolerance η S s := by
  unfold tolerance
  positivity

private lemma norm_error_of_sq_bounds {a b η : ℝ} {S : ℕ}
    (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hη : 0 < η) (hS : 2 ≤ S)
    (hkey : ∀ s : ℕ, 2 ≤ s → s ≤ S →
      |a ^ 2 - b ^ 2| ≤ tolerance η S s * b ^ 2 + 2 * tolerance η S s / ((s : ℝ) - 1)) :
    |a - b| < η := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  by_cases hsmall : b ^ 2 ≤ 1 / (S : ℝ)
  · have hb := hkey S hS (le_refl S)
    have hδS : tolerance η S S ≤ η ^ 2 * (S : ℝ) / 8 := tolerance_le_S S S
    have hSm1 : (S : ℝ) / 2 ≤ (S : ℝ) - 1 := by linarith
    have hSm1_pos : (0 : ℝ) < (S : ℝ) - 1 := by linarith
    have ht1 : tolerance η S S * b ^ 2 ≤ η ^ 2 / 8 := by
      calc
        tolerance η S S * b ^ 2 ≤ (η ^ 2 * (S : ℝ) / 8) * (1 / (S : ℝ)) :=
          mul_le_mul hδS hsmall (sq_nonneg _) (by positivity)
        _ = η ^ 2 / 8 := by field_simp [ne_of_gt hS_pos]
    have ht2 : 2 * tolerance η S S / ((S : ℝ) - 1) ≤ η ^ 2 / 2 := by
      rw [div_le_iff₀ hSm1_pos]
      have : 2 * tolerance η S S ≤ η ^ 2 * (S : ℝ) / 4 := by linarith
      nlinarith [sq_nonneg η]
    have hsq_lt : |a ^ 2 - b ^ 2| < η ^ 2 := by
      have : η ^ 2 / 8 + η ^ 2 / 2 < η ^ 2 := by nlinarith [sq_pos_of_pos hη]
      linarith
    have habs_sq : |a - b| ^ 2 ≤ |a ^ 2 - b ^ 2| := by
      have hfactor : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
      rw [hfactor, abs_mul, sq]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : |a - b| ≤ a + b := by
        rw [abs_le]
        constructor <;> linarith
      exact h1.trans (le_abs_self _)
    have hsq2 : |a - b| ^ 2 < η ^ 2 := lt_of_le_of_lt habs_sq hsq_lt
    nlinarith [abs_nonneg (a - b)]
  · push Not at hsmall
    have hb_pos : 0 < b := by
      by_contra h0
      have hb_eq : b = 0 := le_antisymm (not_lt.mp h0) hb0
      rw [hb_eq, zero_pow two_ne_zero] at hsmall
      have : (0 : ℝ) < 1 / (S : ℝ) := div_pos one_pos hS_pos
      linarith
    have hdiv_norm : |a - b| ≤ |a ^ 2 - b ^ 2| / b := by
      rw [le_div_iff₀ hb_pos]
      have hfactor : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
      rw [hfactor, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have : b ≤ a + b := by linarith
      exact this.trans (le_abs_self _)
    suffices hlt : |a ^ 2 - b ^ 2| < η * b by
      exact lt_of_le_of_lt hdiv_norm ((div_lt_iff₀ hb_pos).mpr hlt)
    have hsqrt2 : Real.sqrt 2 < 1.5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    by_cases hbig : 1 / 2 < b ^ 2
    · have hb := hkey 2 (le_refl 2) hS
      have hδ2 : tolerance η S 2 ≤ η * Real.sqrt 2 / 8 := by
        simpa using tolerance_le_sqrt (η := η) S 2
      have h2m1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
      rw [h2m1, div_one] at hb
      have hbound : tolerance η S 2 * b ^ 2 + 2 * tolerance η S 2 ≤
          η * Real.sqrt 2 / 8 * 3 := by
        have hb2_le : b ^ 2 ≤ 1 := by nlinarith
        have hδ_nn : 0 ≤ tolerance η S 2 := tolerance_nonneg hη S 2
        nlinarith
      have hb_gt : 0.7 < b := by nlinarith
      nlinarith
    · push Not at hbig
      have hinv_ge2 : (2 : ℝ) ≤ 1 / b ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hb_pos)]
        linarith
      have hinv_ltS : 1 / b ^ 2 < (S : ℝ) := by
        rw [div_lt_iff₀ (sq_pos_of_pos hb_pos)]
        have := (div_lt_iff₀ hS_pos).mp hsmall
        linarith
      obtain ⟨s, hs_eq⟩ : ∃ s : ℕ, s = ⌈1 / b ^ 2⌉₊ := ⟨_, rfl⟩
      have hs_ge_inv : 1 / b ^ 2 ≤ (s : ℝ) := hs_eq ▸ Nat.le_ceil _
      have hs2 : 2 ≤ s := by
        have : (2 : ℝ) ≤ (s : ℝ) := le_trans hinv_ge2 hs_ge_inv
        exact_mod_cast this
      have hsS : s ≤ S := hs_eq ▸ Nat.ceil_le.mpr (le_of_lt hinv_ltS)
      have hs_lt : (s : ℝ) < 1 / b ^ 2 + 1 := hs_eq ▸ Nat.ceil_lt_add_one (by positivity)
      have hs_le_two : (s : ℝ) ≤ 2 / b ^ 2 := by
        have hsum : 1 / b ^ 2 + 1 / b ^ 2 = 2 / b ^ 2 := by ring
        linarith
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsm1_ge : (s : ℝ) / 2 ≤ (s : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
        linarith
      have hsm1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
      have hb := hkey s hs2 hsS
      have hδs : tolerance η S s ≤ η * Real.sqrt (s : ℝ) / 8 := tolerance_le_sqrt S s
      have hδs_nn : 0 ≤ tolerance η S s := tolerance_nonneg hη S s
      have hinv_s_le : (s : ℝ)⁻¹ ≤ b ^ 2 := by
        rw [← one_div, div_le_iff₀ hs_pos]
        have := (div_le_iff₀ (sq_pos_of_pos hb_pos)).mp hs_ge_inv
        linarith
      have ht2 : 2 * tolerance η S s / ((s : ℝ) - 1) ≤ 4 * tolerance η S s * b ^ 2 := by
        have h1 : 2 * tolerance η S s / ((s : ℝ) - 1) ≤ 4 * tolerance η S s / (s : ℝ) := by
          rw [div_le_div_iff₀ hsm1_pos hs_pos]
          nlinarith only [hsm1_ge, hδs_nn]
        have h2 : 4 * tolerance η S s / (s : ℝ) ≤ 4 * tolerance η S s * b ^ 2 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv_s_le (by linarith only [hδs_nn])
        exact h1.trans h2
      have hsqrt_le : Real.sqrt (s : ℝ) ≤ Real.sqrt 2 / b := by
        have hsq : Real.sqrt (s : ℝ) ≤ Real.sqrt (2 / b ^ 2) := Real.sqrt_le_sqrt hs_le_two
        rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (le_of_lt hb_pos)] at hsq
        exact hsq
      have h5 : 5 * tolerance η S s * b ^ 2 ≤ 5 * (η * Real.sqrt 2 / 8) * b := by
        have h1 : 5 * tolerance η S s * b ^ 2 ≤ 5 * (η * Real.sqrt (s : ℝ) / 8) * b ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hδs (by norm_num)) (sq_nonneg b)
        have h2 : 5 * (η * Real.sqrt (s : ℝ) / 8) * b ^ 2 ≤
            5 * (η * (Real.sqrt 2 / b) / 8) * b ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg b)
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hη))
            (by norm_num)
        refine (h1.trans h2).trans_eq ?_
        field_simp [ne_of_gt hb_pos]
      have hfinal : 5 * (η * Real.sqrt 2 / 8) * b < η * b := by
        have hpos : 0 < η * b := mul_pos hη hb_pos
        nlinarith only [hsqrt2, hpos]
      linarith only [hb, ht2, h5, hfinal]

end DetTerminalEmbedding1373.Real

theorem solution {d m : ℕ} (Y : Set (DetTerminalEmbedding1373.Real.E d)) (_hfin : Y.Finite)
    (hball : Y ⊆ DetTerminalEmbedding1373.Real.unitBall d) (η : ℝ) (hη : 0 < η) (_hηhalf : η ≤ 1 / 2)
    (S : ℕ) (hS : 2 ≤ S) (_hSmax : (S : ℝ) ≤ 1 / η ^ 2)
    (A : DetTerminalEmbedding1373.Real.E d →ₗ[ℝ] DetTerminalEmbedding1373.Real.E m)
    (htest : ∀ s ∈ Finset.Icc 1 S, ∀ z ∈ DetTerminalEmbedding1373.Real.empiricalSet Y s,
      |‖A z‖ ^ 2 - ‖z‖ ^ 2| ≤ DetTerminalEmbedding1373.Real.tolerance η S s * ‖z‖ ^ 2) :
    ∀ z ∈ convexHull ℝ Y, |‖A z‖ - ‖z‖| < η := by
  open DetTerminalEmbedding1373.Real in
  intro z hz
  -- Represent z as a finite convex combination of points in Y.
  rw [convexHull_eq] at hz
  rcases hz with ⟨ι, t, w, y, hw₀, hw₁, hy, hz_eq⟩
  let p : t → ℝ := fun i => w i.1
  let y' : t → E d := fun i => y i.1
  have hp₀ : ∀ i : t, 0 ≤ p i := fun i => hw₀ i.1 i.2
  have hp₁ : ∑ i : t, p i = 1 := by
    simpa [p] using (Finset.sum_attach t w).trans hw₁
  have hy' : ∀ i : t, y' i ∈ Y := fun i => hy i.1 i.2
  have hz_sum : ∑ i : t, p i • y' i = z := by
    have hcm := Finset.centerMass_eq_of_sum_1 t y hw₁
    rw [← hz_eq, hcm]
    simpa [p, y'] using Finset.sum_attach t (fun x => w x • y x)
  have hnorm_y_le : ∀ i : t, ‖y' i‖ ≤ 1 := fun i => hball (hy' i)
  have hsum_norm_sq_le : ∑ i : t, p i * ‖y' i‖ ^ 2 ≤ 1 := by
    calc
      ∑ i : t, p i * ‖y' i‖ ^ 2 ≤ ∑ i : t, p i * 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ‖y' i‖ ^ 2 ≤ 1 := by nlinarith [hnorm_y_le i, norm_nonneg (y' i)]
        exact mul_le_mul_of_nonneg_left h1 (hp₀ i)
      _ = 1 := by simp_rw [mul_one]; exact hp₁
  have hz_norm_le : ‖z‖ ≤ 1 := by
    rw [← hz_sum]
    calc
      ‖∑ i : t, p i • y' i‖ ≤ ∑ i : t, ‖p i • y' i‖ := norm_sum_le _ _
      _ = ∑ i : t, p i * ‖y' i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp₀ i)]
      _ ≤ ∑ i : t, p i * 1 := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hnorm_y_le i) (hp₀ i)
      _ = 1 := by simp_rw [mul_one]; exact hp₁
  -- Core variance-subtraction bound for any 2 ≤ s ≤ S.
  have hkey : ∀ s : ℕ, 2 ≤ s → s ≤ S →
      |‖A z‖ ^ 2 - ‖z‖ ^ 2| ≤
        tolerance η S s * ‖z‖ ^ 2 + 2 * tolerance η S s / ((s : ℝ) - 1) := by
    intro s hs2 hsS
    have hs_pos : 0 < s := by omega
    have hs_cast_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hsm1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      linarith
    have hs_mem : s ∈ Finset.Icc 1 S := Finset.mem_Icc.mpr ⟨by omega, hsS⟩
    have h1_mem : 1 ∈ Finset.Icc 1 S := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    let w_emp : (Fin s → t) → E d := fun f => (s : ℝ)⁻¹ • ∑ r : Fin s, y' (f r)
    have hE_A := expected_norm_sq_empirical p hp₁ y' A hs_pos
    have hE_id := expected_norm_sq_empirical p hp₁ y' LinearMap.id hs_pos
    simp only [LinearMap.id_apply] at hE_id
    rw [hz_sum] at hE_A hE_id
    have hdiff_id :
        ((s : ℝ) - 1) / (s : ℝ) * (‖A z‖ ^ 2 - ‖z‖ ^ 2) =
        (∑ f : Fin s → t, (∏ r : Fin s, p (f r)) * (‖A (w_emp f)‖ ^ 2 - ‖w_emp f‖ ^ 2)) -
        (s : ℝ)⁻¹ * (∑ i : t, p i * (‖A (y' i)‖ ^ 2 - ‖y' i‖ ^ 2)) := by
      have hsub :
          (∑ f : Fin s → t, (∏ r : Fin s, p (f r)) * (‖A (w_emp f)‖ ^ 2 - ‖w_emp f‖ ^ 2)) =
          (∑ f : Fin s → t, (∏ r : Fin s, p (f r)) * ‖A (w_emp f)‖ ^ 2) -
          (∑ f : Fin s → t, (∏ r : Fin s, p (f r)) * ‖w_emp f‖ ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun f _ => by ring
      have hsub1 :
          (∑ i : t, p i * (‖A (y' i)‖ ^ 2 - ‖y' i‖ ^ 2)) =
          (∑ i : t, p i * ‖A (y' i)‖ ^ 2) - (∑ i : t, p i * ‖y' i‖ ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hsub1]
      dsimp only [w_emp]
      rw [hE_A, hE_id]
      ring
    have hterm_s :
        |∑ f : Fin s → t, (∏ r : Fin s, p (f r)) * (‖A (w_emp f)‖ ^ 2 - ‖w_emp f‖ ^ 2)| ≤
        tolerance η S s * (((s : ℝ) - 1) / (s : ℝ) * ‖z‖ ^ 2 + (s : ℝ)⁻¹) := by
      have h1 :
          |∑ f : Fin s → t, (∏ r : Fin s, p (f r)) * (‖A (w_emp f)‖ ^ 2 - ‖w_emp f‖ ^ 2)| ≤
          ∑ f : Fin s → t, (∏ r : Fin s, p (f r)) * (tolerance η S s * ‖w_emp f‖ ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
        have hW : 0 ≤ ∏ r : Fin s, p (f r) := Finset.prod_nonneg fun r _ => hp₀ (f r)
        rw [abs_mul, abs_of_nonneg hW]
        refine mul_le_mul_of_nonneg_left ?_ hW
        exact htest s hs_mem (w_emp f) ⟨fun r => y' (f r), fun r => hy' (f r), rfl⟩
      refine h1.trans ?_
      have hpull :
          ∑ f : Fin s → t, (∏ r : Fin s, p (f r)) * (tolerance η S s * ‖w_emp f‖ ^ 2) =
          tolerance η S s * ∑ f : Fin s → t, (∏ r : Fin s, p (f r)) * ‖w_emp f‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => by ring
      rw [hpull]
      dsimp only [w_emp]
      rw [hE_id]
      refine mul_le_mul_of_nonneg_left ?_ (tolerance_nonneg hη S s)
      have : (s : ℝ)⁻¹ * (∑ i : t, p i * ‖y' i‖ ^ 2) ≤ (s : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hsum_norm_sq_le (inv_nonneg.mpr (le_of_lt hs_cast_pos))
      linarith
    have hterm_1 :
        |(s : ℝ)⁻¹ * ∑ i : t, p i * (‖A (y' i)‖ ^ 2 - ‖y' i‖ ^ 2)| ≤
        (s : ℝ)⁻¹ * tolerance η S 1 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hs_cast_pos))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hs_cast_pos))
      have h1 :
          |∑ i : t, p i * (‖A (y' i)‖ ^ 2 - ‖y' i‖ ^ 2)| ≤
          ∑ i : t, p i * (tolerance η S 1 * ‖y' i‖ ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hp₀ i)]
        refine mul_le_mul_of_nonneg_left ?_ (hp₀ i)
        have hmem1 : y' i ∈ empiricalSet Y 1 := by
          refine ⟨fun _ => y' i, fun _ => hy' i, ?_⟩
          simp
        exact htest 1 h1_mem (y' i) hmem1
      refine h1.trans ?_
      have hpull :
          ∑ i : t, p i * (tolerance η S 1 * ‖y' i‖ ^ 2) =
          tolerance η S 1 * ∑ i : t, p i * ‖y' i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull]
      calc
        tolerance η S 1 * ∑ i : t, p i * ‖y' i‖ ^ 2 ≤ tolerance η S 1 * 1 :=
          mul_le_mul_of_nonneg_left hsum_norm_sq_le (tolerance_nonneg hη S 1)
        _ = tolerance η S 1 := mul_one _
    have hcombined :
        ((s : ℝ) - 1) / (s : ℝ) * |‖A z‖ ^ 2 - ‖z‖ ^ 2| ≤
        tolerance η S s * (((s : ℝ) - 1) / (s : ℝ) * ‖z‖ ^ 2) +
        (s : ℝ)⁻¹ * (2 * tolerance η S s) := by
      have hfrac_pos : 0 < ((s : ℝ) - 1) / (s : ℝ) := div_pos hsm1_pos hs_cast_pos
      calc
        ((s : ℝ) - 1) / (s : ℝ) * |‖A z‖ ^ 2 - ‖z‖ ^ 2|
          = |((s : ℝ) - 1) / (s : ℝ) * (‖A z‖ ^ 2 - ‖z‖ ^ 2)| := by
              rw [abs_mul, abs_of_pos hfrac_pos]
        _ ≤ |∑ f : Fin s → t, (∏ r : Fin s, p (f r)) * (‖A (w_emp f)‖ ^ 2 - ‖w_emp f‖ ^ 2)| +
            |(s : ℝ)⁻¹ * (∑ i : t, p i * (‖A (y' i)‖ ^ 2 - ‖y' i‖ ^ 2))| := by
              rw [hdiff_id]; exact abs_sub _ _
        _ ≤ tolerance η S s * (((s : ℝ) - 1) / (s : ℝ) * ‖z‖ ^ 2 + (s : ℝ)⁻¹) +
            (s : ℝ)⁻¹ * tolerance η S 1 := add_le_add hterm_s hterm_1
        _ ≤ tolerance η S s * (((s : ℝ) - 1) / (s : ℝ) * ‖z‖ ^ 2) +
            (s : ℝ)⁻¹ * (2 * tolerance η S s) := by
              have hmono : tolerance η S 1 ≤ tolerance η S s := tolerance_mono hη S (by omega)
              have hinv_nn : 0 ≤ (s : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hs_cast_pos)
              nlinarith
    have hdiv : ((s : ℝ) - 1) / (s : ℝ) ≠ 0 := ne_of_gt (div_pos hsm1_pos hs_cast_pos)
    have hmul := mul_le_mul_of_nonneg_left hcombined
      (le_of_lt (div_pos hs_cast_pos hsm1_pos))
    have hL : (s : ℝ) / ((s : ℝ) - 1) * (((s : ℝ) - 1) / (s : ℝ) * |‖A z‖ ^ 2 - ‖z‖ ^ 2|) =
        |‖A z‖ ^ 2 - ‖z‖ ^ 2| := by
      field_simp [ne_of_gt hs_cast_pos, ne_of_gt hsm1_pos]
    have hR : (s : ℝ) / ((s : ℝ) - 1) *
        (tolerance η S s * (((s : ℝ) - 1) / (s : ℝ) * ‖z‖ ^ 2) +
          (s : ℝ)⁻¹ * (2 * tolerance η S s)) =
        tolerance η S s * ‖z‖ ^ 2 + 2 * tolerance η S s / ((s : ℝ) - 1) := by
      field_simp [ne_of_gt hs_cast_pos, ne_of_gt hsm1_pos]
    linarith
  exact norm_error_of_sq_bounds (norm_nonneg (A z)) (norm_nonneg z) hz_norm_le hη hS hkey
