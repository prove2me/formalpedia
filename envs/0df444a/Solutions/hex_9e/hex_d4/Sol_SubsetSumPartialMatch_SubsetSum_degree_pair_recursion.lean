-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.degree_pair_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:47:06.299198+00:00
-- url     : https://prove2.me/submissions/2303f110-2a01-490e-a3ef-e88f9cbf6ce6

import Mathlib
import Definitions.hex_6a.hex_2b.Def_SubsetSumPartialMatch_SubsetSum_DegreePairs

open Real

namespace SubsetSumPartialMatch.SubsetSum.ALProof

variable {m : ℕ} (W : Fin m → List (ℝ × ℝ))

/-- termwise value -/
lemma term_ge_one {p : ℝ × ℝ} (hp : 1 ≤ p.1 ∧ 1 ≤ p.2) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    1 ≤ p.1 ^ τ * p.2 ^ (1 - τ) :=
  one_le_mul_of_one_le_of_one_le (one_le_rpow hp.1 h0) (one_le_rpow hp.2 (by linarith))

lemma listVolume_cons (p : ℝ × ℝ) (l : List (ℝ × ℝ)) (τ : ℝ) :
    listVolume (p :: l) τ = p.1 ^ τ * p.2 ^ (1 - τ) + listVolume l τ := by
  simp [listVolume]

lemma listVolume_nonneg (l : List (ℝ × ℝ)) (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2) (τ : ℝ) :
    0 ≤ listVolume l τ := by
  induction l with
  | nil => simp [listVolume]
  | cons p l ih =>
    rw [listVolume_cons]
    have hp := hl p (by simp)
    have := ih (fun q hq => hl q (by simp [hq]))
    have : 0 ≤ p.1 ^ τ * p.2 ^ (1 - τ) :=
      mul_nonneg (rpow_nonneg (by linarith [hp.1]) _) (rpow_nonneg (by linarith [hp.2]) _)
    linarith

lemma listVolume_ge_one (l : List (ℝ × ℝ)) (hl : IsDegreePairList l) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : 1 ≤ listVolume l τ := by
  obtain ⟨hne, hl⟩ := hl
  cases l with
  | nil => exact absurd rfl hne
  | cons p l =>
    rw [listVolume_cons]
    have := listVolume_nonneg l (fun q hq => hl q (by simp [hq])) τ
    have := term_ge_one (hl p (by simp)) h0 h1
    linarith

/-- upper bound by a constant -/
lemma listVolume_le_sum (l : List (ℝ × ℝ)) (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2) {τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : listVolume l τ ≤ (l.map fun p => p.1 + p.2).sum := by
  induction l with
  | nil => simp [listVolume]
  | cons p l ih =>
    rw [listVolume_cons, List.map_cons, List.sum_cons]
    have hp := hl p (by simp)
    have := ih (fun q hq => hl q (by simp [hq]))
    have hg := geom_mean_le_arith_mean2_weighted h0 (by linarith : 0 ≤ 1 - τ)
      (by linarith [hp.1] : 0 ≤ p.1) (by linarith [hp.2] : 0 ≤ p.2) (by ring)
    nlinarith [hp.1, hp.2]

/-- Lipschitz bound in log scale -/
lemma listVolume_lip (l : List (ℝ × ℝ)) (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2) (L : ℝ)
    (hL : ∀ p ∈ l, |log p.1 - log p.2| ≤ L) (τ τ' : ℝ) :
    listVolume l τ' ≤ exp (L * |τ' - τ|) * listVolume l τ := by
  induction l with
  | nil => simp [listVolume]
  | cons p l ih =>
    rw [listVolume_cons, listVolume_cons, mul_add]
    have hp := hl p (by simp)
    have ih' := ih (fun q hq => hl q (by simp [hq])) (fun q hq => hL q (by simp [hq]))
    have ha : 0 < p.1 := by linarith [hp.1]
    have hb : 0 < p.2 := by linarith [hp.2]
    have key : p.1 ^ τ' * p.2 ^ (1 - τ') ≤ exp (L * |τ' - τ|) * (p.1 ^ τ * p.2 ^ (1 - τ)) := by
      rw [rpow_def_of_pos ha, rpow_def_of_pos hb, rpow_def_of_pos ha, rpow_def_of_pos hb,
        ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      have h1 : log p.1 * τ' + log p.2 * (1 - τ') =
          (log p.1 * τ + log p.2 * (1 - τ)) + (τ' - τ) * (log p.1 - log p.2) := by ring
      rw [h1]
      have h2 : (τ' - τ) * (log p.1 - log p.2) ≤ L * |τ' - τ| := by
        calc (τ' - τ) * (log p.1 - log p.2) ≤ |(τ' - τ) * (log p.1 - log p.2)| := le_abs_self _
          _ = |τ' - τ| * |log p.1 - log p.2| := abs_mul _ _
          _ ≤ |τ' - τ| * L := mul_le_mul_of_nonneg_left (hL p (by simp)) (abs_nonneg _)
          _ = L * |τ' - τ| := by ring
      linarith
    linarith

/-- positivity of recF -/
lemma recF_pos (hW : ∀ i, IsDegreePairList (W i)) [hm : Nonempty (Fin m)] :
    ∀ (d : ℕ) (lam : ℝ), 0 < lam → 0 < recF W d lam := by
  intro d
  induction d with
  | zero => intro lam hl; simp [recF]; linarith
  | succ d ih =>
    intro lam hl
    simp only [recF]
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i =>
      ((W i).map fun p => p.1 * recF W d (lam * p.2 / p.1)).sum)
    rw [← hi]
    obtain ⟨hne, hpl⟩ := hW i
    have aux : ∀ l : List (ℝ × ℝ), (∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2) → l ≠ [] →
        0 < (l.map fun p => p.1 * recF W d (lam * p.2 / p.1)).sum := by
      intro l
      induction l with
      | nil => intro _ h; exact absurd rfl h
      | cons p l ih2 =>
        intro hl2 _
        have hp := hl2 p (by simp)
        have h1 : 0 < p.1 * recF W d (lam * p.2 / p.1) :=
          mul_pos (by linarith [hp.1]) (ih _ (div_pos (mul_pos hl (by linarith [hp.2]))
            (by linarith [hp.1])))
        rw [List.map_cons, List.sum_cons]
        rcases l with _ | ⟨q, l⟩
        · simpa using h1
        · have := ih2 (fun q hq => hl2 q (by simp [hq])) (by simp)
          linarith
    exact aux _ hpl hne

lemma recF_succ_le (hW : ∀ i, IsDegreePairList (W i)) [Nonempty (Fin m)] (d : ℕ) (lam : ℝ)
    (hl : 0 < lam) (i : Fin m) :
    recF W (d + 1) lam ≤ ((W i).map fun p => p.1 * recF W d (lam * p.2 / p.1)).sum := by
  simp only [recF]
  apply ciInf_le (Set.finite_range _).bddBelow

lemma rpow_ident {p1 p2 lam a : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (hlam : 0 < lam) :
    p1 * (lam * p2 / p1) ^ (1 - a) = lam ^ (1 - a) * (p1 ^ a * p2 ^ (1 - a)) := by
  have e1 : (lam * p2 / p1) ^ (1 - a) = lam ^ (1 - a) * p2 ^ (1 - a) / p1 ^ (1 - a) := by
    rw [div_rpow (by positivity) hp1.le, mul_rpow hlam.le hp2.le]
  have e2 : p1 ^ a * p1 ^ (1 - a) = p1 := by
    rw [← rpow_add hp1]; simp
  have h3 : 0 < p1 ^ (1 - a) := rpow_pos_of_pos hp1 _
  rw [e1, mul_div_assoc', div_eq_iff h3.ne']
  conv_lhs => rw [← e2]
  ring

lemma rearrange (l : List (ℝ × ℝ)) (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2) (F : ℝ → ℝ) (lam : ℝ)
    (hlam : 0 < lam) (N : ℕ) (c α : ℕ → ℝ) (D : ℝ)
    (hF : ∀ μ, 0 < μ → F μ ≤ D * ∑ k ∈ Finset.range (N + 1), c k * μ ^ (1 - α k)) :
    (l.map fun p => p.1 * F (lam * p.2 / p.1)).sum ≤
      D * ∑ k ∈ Finset.range (N + 1), c k * lam ^ (1 - α k) * listVolume l (α k) := by
  induction l with
  | nil => simp [listVolume]
  | cons p l ih =>
    have hp := hl p (by simp)
    have ih' := ih (fun q hq => hl q (by simp [hq]))
    have hp1 : 0 < p.1 := by linarith [hp.1]
    have hp2 : 0 < p.2 := by linarith [hp.2]
    rw [List.map_cons, List.sum_cons]
    have hlv : ∀ k, listVolume (p :: l) (α k) =
        p.1 ^ (α k) * p.2 ^ (1 - α k) + listVolume l (α k) := by
      intro k; simp [listVolume]
    simp_rw [hlv, mul_add, Finset.sum_add_distrib, mul_add]
    have h1 : p.1 * F (lam * p.2 / p.1) ≤
        D * ∑ k ∈ Finset.range (N + 1), c k * lam ^ (1 - α k) * (p.1 ^ α k * p.2 ^ (1 - α k)) := by
      have := hF _ (div_pos (mul_pos hlam hp2) hp1)
      calc p.1 * F (lam * p.2 / p.1)
          ≤ p.1 * (D * ∑ k ∈ Finset.range (N + 1), c k * (lam * p.2 / p.1) ^ (1 - α k)) :=
            mul_le_mul_of_nonneg_left this hp1.le
        _ = D * ∑ k ∈ Finset.range (N + 1), c k * lam ^ (1 - α k) *
              (p.1 ^ α k * p.2 ^ (1 - α k)) := by
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro k _
            rw [mul_left_comm, rpow_ident hp1 hp2 hlam]; ring
    linarith

/-- increments of a sequence with second differences ≥ Γ -/
lemma incr_mono (N : ℕ) (φ : ℕ → ℝ) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hφ : ∀ k, 1 ≤ k → k + 1 ≤ N → Γ ≤ 2 * φ k - φ (k - 1) - φ (k + 1)) :
    ∀ j k, 1 ≤ j → j < k → k ≤ N → φ k - φ (k - 1) ≤ φ j - φ (j - 1) - Γ := by
  intro j k hj hjk hkN
  induction k with
  | zero => omega
  | succ k ih =>
    have hk := hφ k (by omega) (by omega)
    have e : k + 1 - 1 = k := by omega
    rw [e]
    rcases Nat.lt_or_ge j k with h | h
    · have := ih h (by omega); linarith
    · have : j = k := by omega
      subst this; linarith

lemma dominance (N : ℕ) (hN : 1 ≤ N) (φ : ℕ → ℝ) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hφ : ∀ k, 1 ≤ k → k + 1 ≤ N → Γ ≤ 2 * φ k - φ (k - 1) - φ (k + 1)) :
    ∃ s, 1 ≤ s ∧ s ≤ N ∧ ∀ k ≤ N, k ≠ s - 1 → k ≠ s →
      exp (φ k) ≤ exp (-Γ / 2) * (exp (φ (s - 1)) + exp (φ s)) := by
  obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) φ
    ⟨0, by simp⟩
  simp only [Finset.mem_range] at hk0 hmax
  have hmax' : ∀ k ≤ N, φ k ≤ φ k0 := fun k hk => hmax k (by omega)
  have hinc := incr_mono N φ Γ hΓ hφ
  -- far terms
  have far : ∀ k ≤ N, (k + 2 ≤ k0 ∨ k0 + 2 ≤ k) → φ k ≤ φ k0 - Γ := by
    intro k hk hk2
    rcases hk2 with h | h
    · -- k ≤ k0 - 2
      have h1 := hinc (k + 1) k0 (by omega) (by omega) (by omega)
      have e1 : k + 1 - 1 = k := by omega
      rw [e1] at h1
      have h2 := hmax' (k0 - 1) (by omega)
      have h3 := hmax' (k + 1) (by omega)
      linarith
    · have h1 := hinc (k0 + 1) k (by omega) (by omega) hk
      have e1 : k0 + 1 - 1 = k0 := by omega
      rw [e1] at h1
      have h2 := hmax' (k - 1) (by omega)
      have h3 := hmax' (k0 + 1) (by omega)
      linarith
  have expbound : ∀ k, φ k ≤ φ k0 - Γ / 2 → ∀ s, (k0 = s - 1 ∨ k0 = s) →
      exp (φ k) ≤ exp (-Γ / 2) * (exp (φ (s - 1)) + exp (φ s)) := by
    intro k hk s hs
    have : exp (φ k) ≤ exp (-Γ / 2) * exp (φ k0) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have hpos : 0 < exp (-Γ / 2) := exp_pos _
    rcases hs with h | h
    · rw [← h]; have := mul_pos hpos (exp_pos (φ s)); linarith
    · rw [← h]; have := mul_pos hpos (exp_pos (φ (k0 - 1))); linarith
  by_cases hk00 : k0 = 0
  · refine ⟨1, le_refl _, hN, fun k hk h1 h2 => ?_⟩
    apply expbound k _ 1 (by omega)
    have := far k hk (by omega); linarith
  by_cases hk0N : k0 = N
  · refine ⟨N, hN, le_refl _, fun k hk h1 h2 => ?_⟩
    apply expbound k _ N (by omega)
    have := far k hk (by omega); linarith
  have hsec := hφ k0 (by omega) (by omega)
  by_cases hcmp : φ (k0 - 1) ≤ φ (k0 + 1)
  · refine ⟨k0 + 1, by omega, by omega, fun k hk h1 h2 => ?_⟩
    apply expbound k _ (k0 + 1) (by omega)
    by_cases hk1 : k = k0 - 1
    · subst hk1; linarith
    · have := far k hk (by omega); linarith
  · refine ⟨k0, by omega, by omega, fun k hk h1 h2 => ?_⟩
    apply expbound k _ k0 (by omega)
    by_cases hk1 : k = k0 + 1
    · subst hk1; push_neg at hcmp; linarith
    · have := far k hk (by omega); linarith


lemma pair_le_sum (N s : ℕ) (hs1 : 1 ≤ s) (hsN : s ≤ N) (T : ℕ → ℝ) (hT : ∀ k, 0 ≤ T k) :
    T (s - 1) + T s ≤ ∑ k ∈ Finset.range (N + 1), T k := by
  have hsub : ({s - 1, s} : Finset ℕ) ⊆ Finset.range (N + 1) := by
    intro x hx; simp at hx; simp; omega
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hT k)
  rwa [Finset.sum_pair (by omega)] at this

theorem B3 (hW : ∀ i, IsDegreePairList (W i)) [Nonempty (Fin m)]
    (N : ℕ) (hN : 1 ≤ N) (ℓ : ℕ → ℝ) (t : ℕ → Fin m) (R γ : ℝ) (hR : 0 ≤ R) (hγ : 0 ≤ γ)
    (H1a : ∀ k, 1 ≤ k → k ≤ N → listVolume (W (t k)) (((k - 1 : ℕ) : ℝ) / N) ≤ exp (ℓ (k - 1)))
    (H1b : ∀ k, 1 ≤ k → k ≤ N → listVolume (W (t k)) ((k : ℝ) / N) ≤ exp (ℓ k))
    (H3 : ∀ k j : ℕ, j ≤ N → listVolume (W (t k)) ((j : ℝ) / N) ≤ R * exp (ℓ j))
    (H2 : ∀ k, 1 ≤ k → k + 1 ≤ N → γ ≤ 2 * ℓ k - ℓ (k - 1) - ℓ (k + 1)) :
    ∀ (d : ℕ) (lam : ℝ), 0 < lam → recF W d lam ≤
      (∏ j ∈ Finset.range d, (1 + R * (N + 1) * exp (-((j : ℝ) + 1) * γ / 2))) *
        ∑ k ∈ Finset.range (N + 1), exp (d * ℓ k) * lam ^ (1 - (k : ℝ) / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  intro d
  induction d with
  | zero =>
    intro lam hl
    simp only [recF, Finset.range_zero, Finset.prod_empty, one_mul, Nat.cast_zero, zero_mul,
      exp_zero]
    have := pair_le_sum N N hN le_rfl (fun k => lam ^ (1 - (k : ℝ) / N))
      (fun k => (rpow_pos_of_pos hl _).le)
    have e1 : lam ^ (1 - ((N - 1 : ℕ) : ℝ) / N) ≥ 0 := (rpow_pos_of_pos hl _).le
    have hsub : ({0, N} : Finset ℕ) ⊆ Finset.range (N + 1) := by
      intro x hx; simp at hx; simp; omega
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k : ℕ => lam ^ (1 - (k : ℝ) / N)) (fun k _ _ => (rpow_pos_of_pos hl _).le)
    rw [Finset.sum_pair (by omega)] at h2
    simp only [Nat.cast_zero, zero_div, sub_zero, rpow_one, div_self hNpos.ne', sub_self,
      rpow_zero] at h2
    linarith
  | succ d ih =>
    intro lam hl
    set P := ∏ j ∈ Finset.range d, (1 + R * (N + 1) * exp (-((j : ℝ) + 1) * γ / 2)) with hP
    have hP0 : 0 ≤ P := Finset.prod_nonneg (fun j _ => by positivity)
    set φ : ℕ → ℝ := fun k => ((d : ℝ) + 1) * ℓ k + (1 - (k : ℝ) / N) * log lam with hφ
    have hφsec : ∀ k, 1 ≤ k → k + 1 ≤ N →
        ((d : ℝ) + 1) * γ ≤ 2 * φ k - φ (k - 1) - φ (k + 1) := by
      intro k hk1 hk2
      have := H2 k hk1 hk2
      have e : 2 * φ k - φ (k - 1) - φ (k + 1) =
          ((d : ℝ) + 1) * (2 * ℓ k - ℓ (k - 1) - ℓ (k + 1)) := by
        simp only [hφ]; push_cast [Nat.cast_sub hk1]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
    obtain ⟨s, hs1, hsN, hdom⟩ := dominance N hN φ (((d : ℝ) + 1) * γ) (by positivity) hφsec
    have hT : ∀ k, exp (((d + 1 : ℕ) : ℝ) * ℓ k) * lam ^ (1 - (k : ℝ) / N) = exp (φ k) := by
      intro k; simp only [hφ]; rw [rpow_def_of_pos hl, ← exp_add]; push_cast; ring_nf
    -- step 1
    have step1 := recF_succ_le W hW d lam hl (t s)
    have step2 := rearrange (W (t s)) (hW (t s)).2 (recF W d) lam hl N
      (fun k => exp (d * ℓ k)) (fun k => (k : ℝ) / N) P (fun μ hμ => ih μ hμ)
    -- per-term bound
    set Q := exp (-(((d : ℝ) + 1) * γ) / 2) with hQ
    have hterm : ∀ k ∈ Finset.range (N + 1),
        exp (d * ℓ k) * lam ^ (1 - (k : ℝ) / N) * listVolume (W (t s)) ((k : ℝ) / N) ≤
          exp (φ k) + R * Q * (exp (φ (s - 1)) + exp (φ s)) := by
      intro k hk
      simp only [Finset.mem_range] at hk
      have hA0 : 0 ≤ exp (d * ℓ k) * lam ^ (1 - (k : ℝ) / N) :=
        mul_nonneg (exp_pos _).le (rpow_pos_of_pos hl _).le
      have hTk : exp (d * ℓ k) * lam ^ (1 - (k : ℝ) / N) * exp (ℓ k) = exp (φ k) := by
        rw [← hT k]; push_cast
        rw [show ((d : ℝ) + 1) * ℓ k = d * ℓ k + ℓ k by ring, exp_add]; ring
      have hRQ : 0 ≤ R * Q * (exp (φ (s - 1)) + exp (φ s)) := by positivity
      by_cases hk1 : k = s - 1 ∨ k = s
      · have hv : listVolume (W (t s)) ((k : ℝ) / N) ≤ exp (ℓ k) := by
          rcases hk1 with h | h
          · subst h; exact H1a s hs1 hsN
          · subst h; exact H1b k hs1 hsN
        have := mul_le_mul_of_nonneg_left hv hA0
        rw [hTk] at this; linarith
      · push_neg at hk1
        have hv := H3 s k (by omega)
        have h1 := mul_le_mul_of_nonneg_left hv hA0
        have h2 : exp (d * ℓ k) * lam ^ (1 - (k : ℝ) / N) * (R * exp (ℓ k)) = R * exp (φ k) := by
          rw [← hTk]; ring
        have h3 := hdom k (by omega) hk1.1 hk1.2
        have h4 : R * exp (φ k) ≤ R * Q * (exp (φ (s - 1)) + exp (φ s)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by rw [hQ]; exact h3) hR
        have := exp_pos (φ k)
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hpair := pair_le_sum N s hs1 hsN (fun k => exp (φ k)) (fun k => (exp_pos _).le)
    have hfin : ∑ k ∈ Finset.range (N + 1), exp (d * ℓ k) * lam ^ (1 - (k : ℝ) / N) *
          listVolume (W (t s)) ((k : ℝ) / N) ≤
        (1 + R * (N + 1) * Q) * ∑ k ∈ Finset.range (N + 1), exp (φ k) := by
      have hRQ : 0 ≤ R * Q := by positivity
      have := mul_le_mul_of_nonneg_left hpair (by positivity : (0:ℝ) ≤ (N + 1) * (R * Q))
      push_cast at hsum
      nlinarith
    rw [Finset.prod_range_succ]
    have hsumT : ∑ k ∈ Finset.range (N + 1), exp (((d + 1 : ℕ) : ℝ) * ℓ k) *
        lam ^ (1 - (k : ℝ) / N) = ∑ k ∈ Finset.range (N + 1), exp (φ k) :=
      Finset.sum_congr rfl (fun k _ => hT k)
    rw [hsumT]
    have hQ' : exp (-((d : ℝ) + 1) * γ / 2) = Q := by rw [hQ]; ring_nf
    rw [hQ']
    calc recF W (d + 1) lam ≤ P * ∑ k ∈ Finset.range (N + 1), exp (d * ℓ k) *
          lam ^ (1 - (k : ℝ) / N) * listVolume (W (t s)) ((k : ℝ) / N) := step1.trans step2
      _ ≤ P * ((1 + R * (N + 1) * Q) * ∑ k ∈ Finset.range (N + 1), exp (φ k)) :=
          mul_le_mul_of_nonneg_left hfin hP0
      _ = _ := by ring


section Final

variable (hW : ∀ i, IsDegreePairList (W i)) [Nonempty (Fin m)]

include hW in
lemma rho_ge_one {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : 1 ≤ ⨅ i, listVolume (W i) τ :=
  le_ciInf (fun i => listVolume_ge_one _ (hW i) h0 h1)

omit [Nonempty (Fin m)] in
lemma rho_le (τ : ℝ) (i : Fin m) : (⨅ i, listVolume (W i) τ) ≤ listVolume (W i) τ :=
  ciInf_le (Set.finite_range _).bddBelow i

include hW in
theorem eps_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : ℕ) (lam : ℝ), 0 < lam → ∀ M : ℝ,
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, (⨅ i, listVolume (W i) τ) ^ d * lam ^ (1 - τ) ≤ M) →
      recF W d lam ≤ K * exp (d * ε / 2) * M := by
  set ρ : ℝ → ℝ := fun τ => ⨅ i, listVolume (W i) τ with hρ
  -- constants
  set L : ℝ := ∑ i, ((W i).map fun p => |log p.1 - log p.2|).sum with hLdef
  have hLi : ∀ i, ∀ p ∈ W i, |log p.1 - log p.2| ≤ L := by
    intro i p hp
    have h1 : |log p.1 - log p.2| ≤ ((W i).map fun p => |log p.1 - log p.2|).sum :=
      List.single_le_sum (fun x hx => by
        simp only [List.mem_map] at hx; obtain ⟨q, _, rfl⟩ := hx; exact abs_nonneg _) _
        (List.mem_map_of_mem hp)
    have h2 : ((W i).map fun p => |log p.1 - log p.2|).sum ≤ L :=
      Finset.single_le_sum (f := fun i => ((W i).map fun p => |log p.1 - log p.2|).sum)
        (fun j _ => List.sum_nonneg (fun x hx => by
          simp only [List.mem_map] at hx; obtain ⟨q, _, rfl⟩ := hx; exact abs_nonneg _))
        (Finset.mem_univ i)
    linarith
  have hL0 : 0 ≤ L := Finset.sum_nonneg (fun j _ => List.sum_nonneg (fun x hx => by
    simp only [List.mem_map] at hx; obtain ⟨q, _, rfl⟩ := hx; exact abs_nonneg _))
  set R : ℝ := ∑ i, ((W i).map fun p => p.1 + p.2).sum with hRdef
  have hRi : ∀ i τ, 0 ≤ τ → τ ≤ 1 → listVolume (W i) τ ≤ R := by
    intro i τ h0 h1
    have h1' := listVolume_le_sum (W i) (hW i).2 h0 h1
    have h2 : ((W i).map fun p => p.1 + p.2).sum ≤ R :=
      Finset.single_le_sum (f := fun i => ((W i).map fun p => p.1 + p.2).sum)
        (fun j _ => List.sum_nonneg (fun x hx => by
          simp only [List.mem_map] at hx; obtain ⟨q, hq, rfl⟩ := hx
          have := (hW j).2 q hq; linarith [this.1, this.2])) (Finset.mem_univ i)
    linarith
  have hR0 : 0 ≤ R := le_trans (by linarith) (hRi (Classical.arbitrary _) 0 le_rfl zero_le_one |>
    fun h => le_trans (listVolume_ge_one _ (hW _) le_rfl zero_le_one) h)
  -- grid
  obtain ⟨N, hN1, hNL⟩ : ∃ N : ℕ, 1 ≤ N ∧ 2 * L / N ≤ ε / 4 := by
    refine ⟨⌈8 * L / ε⌉₊ + 1, by omega, ?_⟩
    have hc := Nat.le_ceil (8 * L / ε)
    have hNpos : (0 : ℝ) < (⌈8 * L / ε⌉₊ + 1 : ℕ) := by positivity
    rw [div_le_iff₀ hNpos]
    push_cast at hNpos ⊢
    have : 8 * L ≤ ε * ⌈8 * L / ε⌉₊ := by
      rw [div_le_iff₀ hε] at hc; linarith
    nlinarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set α : ℕ → ℝ := fun k => (k : ℝ) / N with hα
  have hα0 : ∀ k, 0 ≤ α k := fun k => by positivity
  have hα1 : ∀ k, k ≤ N → α k ≤ 1 := fun k hk => by
    simp only [hα]; rw [div_le_one hNpos]; exact_mod_cast hk
  set u : ℕ → ℝ := fun k => log (ρ (α k)) + 2 * L / N with hu
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  set ψ : ℝ → ℝ := fun y => (Finset.range (N + 1)).sup' hne (fun j => u j - α j * y) with hψ
  have hψge : ∀ y, ∀ j ≤ N, u j - α j * y ≤ ψ y := by
    intro y j hj
    exact (Finset.le_sup'_iff hne).2 ⟨j, by simp; omega, le_rfl⟩
  set G : ℕ → ℝ := fun k => ⨅ y : ℝ, (ψ y + α k * y) with hG
  have hGbdd : ∀ k ≤ N, BddBelow (Set.range fun y : ℝ => ψ y + α k * y) := by
    intro k hk
    refine ⟨u k, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := hψge y k hk; simp only; linarith
  have hGu : ∀ k ≤ N, u k ≤ G k := fun k hk =>
    le_ciInf (fun y => by have := hψge y k hk; linarith)
  have hGconc : ∀ k, 1 ≤ k → k + 1 ≤ N → G (k - 1) + G (k + 1) ≤ 2 * G k := by
    intro k hk1 hk2
    have hmid : ∀ y, α k * y = (α (k - 1) * y + α (k + 1) * y) / 2 := by
      intro y; simp only [hα]; push_cast [Nat.cast_sub hk1]; ring
    have : (G (k - 1) + G (k + 1)) / 2 ≤ G k := by
      apply le_ciInf
      intro y
      have h1 : G (k - 1) ≤ ψ y + α (k - 1) * y := ciInf_le (hGbdd (k - 1) (by omega)) y
      have h2 : G (k + 1) ≤ ψ y + α (k + 1) * y := ciInf_le (hGbdd (k + 1) (by omega)) y
      rw [hmid y]; linarith
    linarith
  set ℓ : ℕ → ℝ := fun k => G k + ε * (α k * (1 - α k)) with hℓ
  -- argmin lists
  have hex : ∀ τ, ∃ i, listVolume (W i) τ = ρ τ := fun τ =>
    exists_eq_ciInf_of_finite (f := fun i => listVolume (W i) τ)
  choose tt htt using hex
  set t : ℕ → Fin m := fun k => tt (α k) with ht
  have hρpos : ∀ k ≤ N, 0 < ρ (α k) := fun k hk =>
    lt_of_lt_of_le zero_lt_one (rho_ge_one W hW (hα0 k) (hα1 k hk))
  have hℓu : ∀ k ≤ N, u k ≤ ℓ k := by
    intro k hk
    have := hGu k hk
    have : 0 ≤ ε * (α k * (1 - α k)) :=
      mul_nonneg hε.le (mul_nonneg (hα0 k) (by linarith [hα1 k hk]))
    simp only [hℓ]; linarith
  have hexpu : ∀ k ≤ N, exp (log (ρ (α k)) + 2 * L / N) ≤ exp (ℓ k) := fun k hk =>
    exp_le_exp.mpr (hℓu k hk)
  have hlip : ∀ i k, 1 ≤ k → k ≤ N →
      listVolume (W i) (α (k - 1)) ≤ exp (L / N) * listVolume (W i) (α k) ∧
      listVolume (W i) (α k) ≤ exp (L / N) * listVolume (W i) (α (k - 1)) := by
    intro i k hk1 hkN
    have hd : |α (k - 1) - α k| = 1 / N := by
      simp only [hα]; push_cast [Nat.cast_sub hk1]
      rw [show ((k : ℝ) - 1) / N - k / N = -(1 / N) by field_simp; ring, abs_neg,
        abs_of_pos (by positivity)]
    have hd' : |α k - α (k - 1)| = 1 / N := by rw [abs_sub_comm]; exact hd
    constructor
    · have := listVolume_lip (W i) (hW i).2 L (hLi i) (α k) (α (k - 1))
      rwa [hd, show L * (1 / N) = L / N by ring] at this
    · have := listVolume_lip (W i) (hW i).2 L (hLi i) (α (k - 1)) (α k)
      rwa [hd', show L * (1 / N) = L / N by ring] at this
  have H1b : ∀ k, 1 ≤ k → k ≤ N → listVolume (W (t k)) ((k : ℝ) / N) ≤ exp (ℓ k) := by
    intro k _ hkN
    have : listVolume (W (t k)) ((k : ℝ) / N) = ρ (α k) := htt (α k)
    rw [this]
    have h := hexpu k hkN
    rw [exp_add, exp_log (hρpos k hkN)] at h
    have : ρ (α k) ≤ ρ (α k) * exp (2 * L / N) :=
      le_mul_of_one_le_right (hρpos k hkN).le (one_le_exp (by positivity))
    linarith
  have H1a : ∀ k, 1 ≤ k → k ≤ N →
      listVolume (W (t k)) (((k - 1 : ℕ) : ℝ) / N) ≤ exp (ℓ (k - 1)) := by
    intro k hk1 hkN
    have e1 := (hlip (t k) k hk1 hkN).1
    have e2 := (hlip (t (k - 1)) k hk1 hkN).2
    have e3 : listVolume (W (t k)) (α k) = ρ (α k) := htt (α k)
    have e4 : listVolume (W (t (k - 1))) (α (k - 1)) = ρ (α (k - 1)) := htt (α (k - 1))
    have e5 : ρ (α k) ≤ listVolume (W (t (k - 1))) (α k) := rho_le W (α k) (t (k - 1))
    have h := hexpu (k - 1) (by omega)
    rw [exp_add, exp_log (hρpos (k - 1) (by omega))] at h
    have hE : exp (2 * L / N) = exp (L / N) * exp (L / N) := by rw [← exp_add]; ring_nf
    rw [hE] at h
    have hpos := exp_pos (L / N)
    show listVolume (W (t k)) (α (k - 1)) ≤ exp (ℓ (k - 1))
    calc listVolume (W (t k)) (α (k - 1)) ≤ exp (L / N) * ρ (α k) := by rw [← e3]; exact e1
      _ ≤ exp (L / N) * (exp (L / N) * ρ (α (k - 1))) := by
          apply mul_le_mul_of_nonneg_left _ hpos.le; rw [← e4]; exact e5.trans e2
      _ ≤ exp (ℓ (k - 1)) := by nlinarith
  have hℓ0 : ∀ j ≤ N, 0 ≤ ℓ j := by
    intro j hj
    have := hℓu j hj
    have : 0 ≤ log (ρ (α j)) := log_nonneg (rho_ge_one W hW (hα0 j) (hα1 j hj))
    have : 0 ≤ 2 * L / N := by positivity
    simp only [hu] at *; linarith
  have H3 : ∀ k j : ℕ, j ≤ N → listVolume (W (t k)) ((j : ℝ) / N) ≤ R * exp (ℓ j) := by
    intro k j hj
    have h1 := hRi (t k) (α j) (hα0 j) (hα1 j hj)
    have h2 : 1 ≤ exp (ℓ j) := one_le_exp (hℓ0 j hj)
    show listVolume (W (t k)) (α j) ≤ R * exp (ℓ j)
    nlinarith
  set γ : ℝ := 2 * ε / N ^ 2 with hγ
  have H2 : ∀ k, 1 ≤ k → k + 1 ≤ N → γ ≤ 2 * ℓ k - ℓ (k - 1) - ℓ (k + 1) := by
    intro k hk1 hk2
    have hc := hGconc k hk1 hk2
    have e : 2 * ℓ k - ℓ (k - 1) - ℓ (k + 1) = (2 * G k - G (k - 1) - G (k + 1)) + γ := by
      simp only [hℓ, hα, hγ]; push_cast [Nat.cast_sub hk1]; field_simp; ring
    rw [e]; linarith
  have hγ0 : 0 ≤ γ := by positivity
  have hB3 := B3 W hW N hN1 ℓ t R γ hR0 hγ0 H1a H1b H3 H2
  -- product bound
  set q : ℝ := exp (-γ / 2) with hq
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := by
    have : 0 < γ := by positivity
    rw [hq, ← exp_zero]; exact exp_lt_exp.mpr (by linarith)
  set D : ℝ := exp (R * (N + 1) / (1 - q)) with hD
  have hprod : ∀ d : ℕ,
      (∏ j ∈ Finset.range d, (1 + R * (N + 1) * exp (-((j : ℝ) + 1) * γ / 2))) ≤ D := by
    intro d
    have h1 : ∀ j : ℕ, exp (-((j : ℝ) + 1) * γ / 2) ≤ q ^ j := by
      intro j
      rw [hq, ← exp_nat_mul, exp_le_exp]
      have : 0 ≤ γ / 2 := by positivity
      nlinarith
    calc (∏ j ∈ Finset.range d, (1 + R * (N + 1) * exp (-((j : ℝ) + 1) * γ / 2)))
        ≤ ∏ j ∈ Finset.range d, exp (R * (N + 1) * q ^ j) := by
          apply Finset.prod_le_prod (fun j _ => by positivity)
          intro j _
          have := add_one_le_exp (R * (N + 1) * exp (-((j : ℝ) + 1) * γ / 2))
          have h2 : R * (N + 1) * exp (-((j : ℝ) + 1) * γ / 2) ≤ R * (N + 1) * q ^ j :=
            mul_le_mul_of_nonneg_left (h1 j) (by positivity)
          have := exp_le_exp.mpr h2
          linarith
      _ = exp (R * (N + 1) * ∑ j ∈ Finset.range d, q ^ j) := by
          rw [← exp_sum, Finset.mul_sum]
      _ ≤ D := by
          have hs : ∑ j ∈ Finset.range d, q ^ j ≤ 1 / (1 - q) := by
            rw [geom_sum_eq (by linarith) d,
              show (q ^ d - 1) / (q - 1) = (1 - q ^ d) / (1 - q) by
                rw [← neg_div_neg_eq]; ring_nf]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 d]) (by linarith)
          rw [hD, exp_le_exp]
          calc R * (N + 1) * ∑ j ∈ Finset.range d, q ^ j ≤ R * (N + 1) * (1 / (1 - q)) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
            _ = R * (N + 1) / (1 - q) := by ring
  refine ⟨D * (N + 1), ?_, ?_⟩
  · have : 1 ≤ D := one_le_exp (by
      apply div_nonneg (by positivity); linarith)
    nlinarith
  intro d lam hlam M hM
  have hrec := hB3 d lam hlam
  -- each term
  have hterm : ∀ k ∈ Finset.range (N + 1),
      exp (d * ℓ k) * lam ^ (1 - (k : ℝ) / N) ≤ exp (d * ε / 2) * M := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have hk' : k ≤ N := by omega
    -- find j
    obtain ⟨j, hjN, hj⟩ : ∃ j ≤ N, d * G k + (1 - α k) * log lam ≤
        d * u j + (1 - α j) * log lam := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · exact ⟨k, hk', by subst hd; simp⟩
      · have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hne (fun j => u j - α j * (log lam / d))
        refine ⟨j, by simp at hj; omega, ?_⟩
        have h1 : G k ≤ ψ (log lam / d) + α k * (log lam / d) :=
          ciInf_le (hGbdd k hk') _
        have h2 : ψ (log lam / d) = u j - α j * (log lam / d) := hjeq
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_left h1 hdpos.le
        have e : (d : ℝ) * (u j - α j * (log lam / d) + α k * (log lam / d)) =
            d * u j - α j * log lam + α k * log lam := by field_simp
        linarith
    have hα1k := hα1 k hk'
    have hquart : α k * (1 - α k) ≤ 1 / 4 := by nlinarith [sq_nonneg (α k - 1 / 2)]
    have hρj := hρpos j hjN
    have hMj := hM (α j) ⟨hα0 j, hα1 j hjN⟩
    have hpowj : ρ (α j) ^ d * lam ^ (1 - α j) =
        exp (d * log (ρ (α j)) + (1 - α j) * log lam) := by
      rw [exp_add, exp_nat_mul, exp_log hρj, rpow_def_of_pos hlam, mul_comm (log lam)]
    have hlhs : exp (d * ℓ k) * lam ^ (1 - (k : ℝ) / N) =
        exp (d * ℓ k + (1 - α k) * log lam) := by
      rw [exp_add, rpow_def_of_pos hlam, mul_comm (log lam)]
    rw [hlhs]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hbound : d * ℓ k + (1 - α k) * log lam ≤
        d * ε / 2 + (d * log (ρ (α j)) + (1 - α j) * log lam) := by
      have e1 : d * ℓ k = d * G k + d * (ε * (α k * (1 - α k))) := by simp only [hℓ]; ring
      have e2 : d * (ε * (α k * (1 - α k))) ≤ d * (ε / 4) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hd0
      have e3 : d * u j = d * log (ρ (α j)) + d * (2 * L / N) := by simp only [hu]; ring
      have e4 : d * (2 * L / N) ≤ d * (ε / 4) := mul_le_mul_of_nonneg_left hNL hd0
      nlinarith
    calc exp (d * ℓ k + (1 - α k) * log lam)
        ≤ exp (d * ε / 2 + (d * log (ρ (α j)) + (1 - α j) * log lam)) := exp_le_exp.mpr hbound
      _ = exp (d * ε / 2) * (ρ (α j) ^ d * lam ^ (1 - α j)) := by rw [exp_add, hpowj]
      _ ≤ exp (d * ε / 2) * M := mul_le_mul_of_nonneg_left hMj (exp_pos _).le
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hS0 : 0 ≤ ∑ k ∈ Finset.range (N + 1), exp (d * ℓ k) * lam ^ (1 - (k : ℝ) / N) :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (exp_pos _).le (rpow_pos_of_pos hlam _).le)
  calc recF W d lam ≤ _ := hrec
    _ ≤ D * ∑ k ∈ Finset.range (N + 1), exp (d * ℓ k) * lam ^ (1 - (k : ℝ) / N) :=
        mul_le_mul_of_nonneg_right (hprod d) hS0
    _ ≤ D * (((N : ℝ) + 1) * (exp (d * ε / 2) * M)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); push_cast at hsum; linarith
    _ = D * (N + 1) * exp (d * ε / 2) * M := by ring

end Final

end SubsetSumPartialMatch.SubsetSum.ALProof

namespace SubsetSumPartialMatch.SubsetSum.ALProof

lemma listVolume_continuous (l : List (ℝ × ℝ)) (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    Continuous (fun τ => listVolume l τ) := by
  induction l with
  | nil => simp [listVolume]; exact continuous_const
  | cons p l ih =>
    have hp := hl p (by simp)
    have h1 : Continuous fun τ : ℝ => p.1 ^ τ * p.2 ^ (1 - τ) :=
      (continuous_const.rpow continuous_id (fun _ => Or.inl (by linarith [hp.1]))).mul
        (continuous_const.rpow (continuous_const.sub continuous_id)
          (fun _ => Or.inl (by linarith [hp.2])))
    have e : (fun τ => listVolume (p :: l) τ) = fun τ => p.1 ^ τ * p.2 ^ (1 - τ) + listVolume l τ := by
      funext τ; exact listVolume_cons p l τ
    rw [e]; exact h1.add (ih (fun q hq => hl q (by simp [hq])))

end SubsetSumPartialMatch.SubsetSum.ALProof

open SubsetSumPartialMatch.SubsetSum SubsetSumPartialMatch.SubsetSum.ALProof Real

theorem solution {m : ℕ} (W : Fin m → List (ℝ × ℝ))
    (hW : ∀ i, IsDegreePairList (W i))
    (hL : ∃ i, IsTrivialLeft (W i)) (hR : ∃ i, IsTrivialRight (W i)) :
    ∃ g : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop g (fun d : ℕ => (d : ℝ)) ∧
      ∀ (d : ℕ) (lam : ℝ), 0 < lam → ∃ t ∈ Set.Icc (0 : ℝ) 1,
        recF W d lam ≤ (2 : ℝ) ^ g d * (⨅ i, listVolume (W i) t) ^ d * lam ^ (1 - t) := by
  obtain ⟨i0, _⟩ := hL
  have : Nonempty (Fin m) := ⟨i0⟩
  choose K hK1 hKb using fun j : ℕ => eps_bound W hW (1 / ((j : ℝ) + 1)) (by positivity)
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  set a : ℕ → ℕ → ℝ := fun j d => logb 2 (K j) + d * (1 / ((j : ℝ) + 1)) / (2 * log 2) with ha
  have ha0 : ∀ j d, 0 ≤ a j d := by
    intro j d
    have : 0 ≤ logb 2 (K j) := logb_nonneg (by norm_num) (hK1 j)
    simp only [ha]; positivity
  have ha2 : ∀ j (d : ℕ), (2 : ℝ) ^ a j d = K j * exp (d * (1 / ((j : ℝ) + 1)) / 2) := by
    intro j d
    simp only [ha]
    rw [rpow_add (by norm_num), rpow_logb (by norm_num) (by norm_num)
      (lt_of_lt_of_le zero_lt_one (hK1 j)), rpow_def_of_pos (by norm_num)]
    congr 2
    field_simp
  set g : ℕ → ℝ := fun d => ⨅ j : ℕ, a j d with hg
  have hgbdd : ∀ d, BddBelow (Set.range fun j => a j d) :=
    fun d => ⟨0, by rintro _ ⟨j, rfl⟩; exact ha0 j d⟩
  have hg0 : ∀ d, 0 ≤ g d := fun d => le_ciInf (fun j => ha0 j d)
  refine ⟨g, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 / c ≤ j := ⟨⌈2 / c⌉₊, Nat.le_ceil _⟩
    have hj' : 1 / ((j : ℝ) + 1) ≤ c / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hc] at hj
      nlinarith
    have hl2 : 1 / 2 < log 2 := by
      have := Real.log_two_gt_d9; linarith
    rw [Filter.eventually_atTop]
    refine ⟨⌈2 * logb 2 (K j) / c⌉₊, fun d hd => ?_⟩
    have hd' : 2 * logb 2 (K j) / c ≤ d := le_trans (Nat.le_ceil _) (by exact_mod_cast hd)
    rw [Real.norm_of_nonneg (hg0 d), Real.norm_of_nonneg (Nat.cast_nonneg d)]
    have h1 : g d ≤ logb 2 (K j) + d * (1 / ((j : ℝ) + 1)) / (2 * log 2) := ciInf_le (hgbdd d) j
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h2 : logb 2 (K j) ≤ c * d / 2 := by
      rw [div_le_iff₀ hc] at hd'; linarith
    have h3 : d * (1 / ((j : ℝ) + 1)) / (2 * log 2) ≤ c * d / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : d * (1 / ((j : ℝ) + 1)) ≤ d * (c / 2) := mul_le_mul_of_nonneg_left hj' hd0
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ c * d / 2) (by linarith : (0 : ℝ) ≤ 2 * log 2 - 1)
      nlinarith
    linarith
  · intro d lam hlam
    set f : ℝ → ℝ := fun τ => (⨅ i, listVolume (W i) τ) ^ d * lam ^ (1 - τ) with hf
    have hρc : Continuous fun τ => ⨅ i, listVolume (W i) τ := by
      have : (fun τ => ⨅ i, listVolume (W i) τ) =
          fun τ => Finset.univ.inf' Finset.univ_nonempty (fun i => listVolume (W i) τ) := by
        funext τ; exact (Finset.inf'_univ_eq_ciInf _).symm
      rw [this]
      exact Continuous.finset_inf'_apply _
        (fun i _ => listVolume_continuous (W i) (hW i).2)
    have hfc : ContinuousOn f (Set.Icc 0 1) :=
      ((hρc.pow d).mul (continuous_const.rpow (continuous_const.sub continuous_id)
        (fun _ => Or.inl hlam.ne'))).continuousOn
    obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 zero_le_one) hfc
    refine ⟨t0, ht0, ?_⟩
    have hM : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (⨅ i, listVolume (W i) τ) ^ d * lam ^ (1 - τ) ≤ f t0 :=
      fun τ hτ => hmax hτ
    have hMpos : 0 < f t0 := by
      simp only [hf]
      exact mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one (rho_ge_one W hW ht0.1 ht0.2)) _)
        (rpow_pos_of_pos hlam _)
    have hrpos := recF_pos W hW d lam hlam
    have hall : ∀ j, logb 2 (recF W d lam / f t0) ≤ a j d := by
      intro j
      rw [logb_le_iff_le_rpow (by norm_num) (div_pos hrpos hMpos), ha2,
        div_le_iff₀ hMpos]
      exact hKb j d lam hlam (f t0) hM
    have hlg : logb 2 (recF W d lam / f t0) ≤ g d := le_ciInf hall
    rw [logb_le_iff_le_rpow (by norm_num) (div_pos hrpos hMpos), div_le_iff₀ hMpos] at hlg
    calc recF W d lam ≤ 2 ^ g d * f t0 := hlg
      _ = _ := by simp only [hf]; ring
