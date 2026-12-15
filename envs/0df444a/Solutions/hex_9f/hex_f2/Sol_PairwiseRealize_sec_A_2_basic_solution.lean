-- Prove2me | solution 1 for PairwiseRealize.sec_A_2_basic_solution
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:28:42.819081+00:00
-- url     : https://prove2.me/submissions/a49eea95-94cf-420c-9988-9feef3b526f4

import Mathlib
import Definitions.hex_79.hex_95.Def_PairwiseRealize_Bundles

open PairwiseRealize

/-- the fractional set -/
noncomputable def PRfrac {k : ℕ} (p : Fin k → ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun a => p a ≠ 0 ∧ p a ≠ 1

lemma PR_reduce {ι : Type} [Fintype ι] (k : ℕ) (G : Fin k → ι → ℝ) (β : Fin k → ℝ) (e : ι → ℝ)
    (p : Fin k → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (heq : ∀ i, ∑ a, (p a - β a) * G a i = e i)
    (hli : ¬ LinearIndependent ℝ (fun a : {a // a ∈ PRfrac p} => G a)) :
    ∃ p' : Fin k → ℝ, (∀ a, 0 ≤ p' a ∧ p' a ≤ 1) ∧ (∀ i, ∑ a, (p' a - β a) * G a i = e i) ∧
      (PRfrac p').card < (PRfrac p).card := by
  classical
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, ⟨a0, ha0⟩⟩ := hli
  set c : Fin k → ℝ := fun a => if h : a ∈ PRfrac p then g ⟨a, h⟩ else 0 with hc
  have hc0 : ∀ a, a ∉ PRfrac p → c a = 0 := fun a h => by simp [hc, h]
  have hsum : ∑ a, c a • G a = 0 := by
    have h1 : ∑ a, c a • G a = ∑ a ∈ PRfrac p, c a • G a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha; rw [hc0 a ha, zero_smul]
    rw [h1, ← Finset.sum_coe_sort (PRfrac p) (fun a => c a • G a), ← hg]
    apply Finset.sum_congr rfl
    intro a _
    simp [hc, a.2]
  have hsumi : ∀ i, ∑ a, c a * G a i = 0 := by
    intro i
    have := congrFun hsum i
    simpa [Finset.sum_apply] using this
  have hfr : ∀ a, c a ≠ 0 → 0 < p a ∧ p a < 1 := by
    intro a hca
    have : a ∈ PRfrac p := by
      by_contra h; exact hca (hc0 a h)
    simp only [PRfrac, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact ⟨lt_of_le_of_ne (hp a).1 (Ne.symm this.1), lt_of_le_of_ne (hp a).2 this.2⟩
  set τ : Fin k → ℝ := fun a => if 0 < c a then (1 - p a) / c a else p a / (- c a) with hτ
  set Supp : Finset (Fin k) := Finset.univ.filter fun a => c a ≠ 0 with hSupp
  have hne : Supp.Nonempty := ⟨a0.1, by
    simp only [hSupp, Finset.mem_filter, Finset.mem_univ, true_and, hc]
    simp [a0.2, ha0]⟩
  obtain ⟨as, has, hmin⟩ := Finset.exists_min_image Supp τ hne
  have hcas : c as ≠ 0 := by simpa [hSupp] using has
  have hτpos : ∀ a, c a ≠ 0 → 0 < τ a := by
    intro a hca
    obtain ⟨h1, h2⟩ := hfr a hca
    simp only [hτ]
    split_ifs with h
    · exact div_pos (by linarith) h
    · have : c a < 0 := lt_of_le_of_ne (not_lt.mp h) hca
      exact div_pos h1 (by linarith)
  set t := τ as with ht
  have htpos : 0 < t := hτpos as hcas
  have hbound : ∀ a, 0 ≤ p a + t * c a ∧ p a + t * c a ≤ 1 := by
    intro a
    by_cases hca : c a = 0
    · simpa [hca] using hp a
    · obtain ⟨h1, h2⟩ := hfr a hca
      have hle : t ≤ τ a := hmin a (by simp [hSupp, hca])
      simp only [hτ] at hle
      split_ifs at hle with h
      · have : t * c a ≤ 1 - p a := by
          rw [le_div_iff₀ h] at hle; exact hle
        have : 0 ≤ t * c a := by positivity
        constructor <;> linarith
      · have hneg : c a < 0 := lt_of_le_of_ne (not_lt.mp h) hca
        have : t * (- c a) ≤ p a := by
          rw [le_div_iff₀ (by linarith)] at hle; exact hle
        have : 0 ≤ t * (- c a) := mul_nonneg htpos.le (by linarith)
        constructor <;> nlinarith
  refine ⟨fun a => p a + t * c a, hbound, ?_, ?_⟩
  · intro i
    have : ∑ a, (p a + t * c a - β a) * G a i =
        ∑ a, (p a - β a) * G a i + t * ∑ a, c a * G a i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intros; ring
    rw [this, heq, hsumi]; ring
  · apply Finset.card_lt_card
    have hsub : PRfrac (fun a => p a + t * c a) ⊆ PRfrac p := by
      intro a ha
      by_contra h
      have h0 := hc0 a h
      simp only [PRfrac, Finset.mem_filter, Finset.mem_univ, true_and, h0, mul_zero, add_zero]
        at ha h
      exact h ha
    refine ⟨hsub, fun hsup => ?_⟩
    have hmem : as ∈ PRfrac p := by
      by_contra h; exact hcas (hc0 as h)
    have := hsup hmem
    simp only [PRfrac, Finset.mem_filter, Finset.mem_univ, true_and] at this
    have hval : p as + t * c as = 0 ∨ p as + t * c as = 1 := by
      simp only [ht, hτ]
      split_ifs with h
      · right; field_simp; ring
      · have hneg : c as < 0 := lt_of_le_of_ne (not_lt.mp h) hcas
        left; field_simp; ring
    rcases hval with h | h
    · exact this.1 h
    · exact this.2 h

lemma PR_exists_indep {ι : Type} [Fintype ι] (k : ℕ) (G : Fin k → ι → ℝ) (β : Fin k → ℝ)
    (e : ι → ℝ) : ∀ (N : ℕ) (p : Fin k → ℝ), (∀ a, 0 ≤ p a ∧ p a ≤ 1) →
    (∀ i, ∑ a, (p a - β a) * G a i = e i) → (PRfrac p).card ≤ N →
    ∃ p' : Fin k → ℝ, (∀ a, 0 ≤ p' a ∧ p' a ≤ 1) ∧ (∀ i, ∑ a, (p' a - β a) * G a i = e i) ∧
      LinearIndependent ℝ (fun a : {a // a ∈ PRfrac p'} => G a) := by
  intro N
  induction N with
  | zero =>
    intro p hp heq hN
    by_cases hli : LinearIndependent ℝ (fun a : {a // a ∈ PRfrac p} => G a)
    · exact ⟨p, hp, heq, hli⟩
    · obtain ⟨p', _, _, h3⟩ := PR_reduce k G β e p hp heq hli
      omega
  | succ N ih =>
    intro p hp heq hN
    by_cases hli : LinearIndependent ℝ (fun a : {a // a ∈ PRfrac p} => G a)
    · exact ⟨p, hp, heq, hli⟩
    · obtain ⟨p', h1, h2, h3⟩ := PR_reduce k G β e p hp heq hli
      exact ih p' h1 h2 (by omega)

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (g : Fin k → ι → ℤ)
    (q0 : Fin k → Bool) (T : ℝ) (hT : 0 ≤ T)
    (hTk : T * Real.sqrt (Fintype.card ι) ≤ (k : ℝ) / 32768)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ ι) ((k : ℝ) / 32768) ⊆
      {y | ∃ p : Fin k → ℝ, (∀ a, p a ∈ Set.Icc (0 : ℝ) 1) ∧
        y = ∑ a, (p a - bitR (q0 a)) • WithLp.toLp 2 (fun i => (g a i : ℝ))})
    (e : ι → ℤ) (he : ∀ i, |(e i : ℝ)| ≤ T) :
    ∃ p : Fin k → ℚ, (∀ a, 0 ≤ p a ∧ p a ≤ 1) ∧
      (∀ i, ∑ a, (p a - (bv (q0 a) : ℚ)) * (g a i : ℚ) = (e i : ℚ)) ∧
      (Finset.univ.filter fun a => p a ≠ 0 ∧ p a ≠ 1).card ≤ Fintype.card ι := by
  classical
  -- real solution from the ball
  have hnorm : ‖(WithLp.toLp 2 (fun i => (e i : ℝ)) : EuclideanSpace ℝ ι)‖ ≤ (k : ℝ) / 32768 := by
    refine le_trans ?_ hTk
    rw [EuclideanSpace.norm_eq]
    have h1 : ∑ i, ‖(e i : ℝ)‖ ^ 2 ≤ (Fintype.card ι : ℝ) * T ^ 2 := by
      have : ∀ i ∈ (Finset.univ : Finset ι), ‖(e i : ℝ)‖ ^ 2 ≤ T ^ 2 := by
        intro i _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (he i) 2
      have := Finset.sum_le_sum this
      simpa using this
    calc Real.sqrt (∑ i, ‖(e i : ℝ)‖ ^ 2) ≤ Real.sqrt ((Fintype.card ι : ℝ) * T ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = T * Real.sqrt (Fintype.card ι) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hT, mul_comm]
  obtain ⟨p0, hp0, hy0⟩ := hball (by simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm)
  set G : Fin k → ι → ℝ := fun a i => (g a i : ℝ) with hG
  set β : Fin k → ℝ := fun a => bitR (q0 a) with hβ
  have heq0 : ∀ i, ∑ a, (p0 a - β a) * G a i = (e i : ℝ) := by
    intro i
    have := congrFun (congrArg WithLp.ofLp hy0) i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    exact this.symm
  obtain ⟨p, hp, heq, hli⟩ := PR_exists_indep k G β (fun i => (e i : ℝ)) _ p0
    (fun a => hp0 a) heq0 le_rfl
  -- a ℚ-linear retraction ℝ → ℚ
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton ℚ ℝ 1) (by
      rw [LinearMap.ker_eq_bot]
      intro x y h
      simpa [LinearMap.toSpanSingleton_apply] using h)
  have hφq : ∀ r : ℚ, φ (r : ℝ) = r := by
    intro r
    have := LinearMap.congr_fun hφ r
    simpa [LinearMap.toSpanSingleton_apply] using this
  have hφz : ∀ z : ℤ, φ (z : ℝ) = z := by
    intro z
    have := hφq z
    simpa using this
  set p' : Fin k → ℚ := fun a => φ (p a) with hp'
  have heqQ : ∀ i, ∑ a, (p' a - (bv (q0 a) : ℚ)) * (g a i : ℚ) = (e i : ℚ) := by
    intro i
    have h := congrArg φ (heq i)
    rw [hφz, map_sum] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro a _
    have : (p a - β a) * G a i = ((g a i : ℤ) : ℚ) • (p a - β a) := by
      rw [Rat.smul_def]; simp [hG]; ring
    rw [this, map_smul, map_sub, hβ]
    simp only [bitR, hφz, smul_eq_mul, hp']
    ring
  have hcast : ∀ a, (p' a : ℝ) = p a := by
    have hd : ∀ i, ∑ a, ((p' a : ℝ) - p a) * G a i = 0 := by
      intro i
      have h1 : ∑ a, ((p' a : ℝ) - β a) * G a i = (e i : ℝ) := by
        have := congrArg (fun r : ℚ => (r : ℝ)) (heqQ i)
        simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast] at this
        exact this
      have h2 := heq i
      have : ∑ a, ((p' a : ℝ) - p a) * G a i =
          ∑ a, ((p' a : ℝ) - β a) * G a i - ∑ a, (p a - β a) * G a i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intros; ring
      rw [this, h1, h2]; ring
    have hout : ∀ a, a ∉ PRfrac p → (p' a : ℝ) = p a := by
      intro a ha
      simp only [PRfrac, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at ha
      rcases ha with h | h
      · simp [hp', h]
      · have := hφq 1
        simp only [Rat.cast_one] at this
        simp [hp', h, this]
    rw [Fintype.linearIndependent_iff] at hli
    have hz := hli (fun a => (p' a.1 : ℝ) - p a.1) (by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hd i, Finset.sum_coe_sort (PRfrac p) (fun a => ((p' a : ℝ) - p a) * G a i)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      rw [hout a ha]; ring)
    intro a
    by_cases ha : a ∈ PRfrac p
    · have := hz ⟨a, ha⟩
      linarith
    · exact hout a ha
  refine ⟨p', ?_, heqQ, ?_⟩
  · intro a
    have h := hp a
    rw [← hcast a] at h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have hfil : (Finset.univ.filter fun a => p' a ≠ 0 ∧ p' a ≠ 1) = PRfrac p := by
      ext a
      simp only [PRfrac, Finset.mem_filter, Finset.mem_univ, true_and, ← hcast a]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [hfil]
    have := hli.fintype_card_le_finrank
    simpa using this
