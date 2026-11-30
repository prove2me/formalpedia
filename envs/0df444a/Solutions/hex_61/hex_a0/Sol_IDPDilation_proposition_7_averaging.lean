-- Prove2me | solution 1 for IDPDilation.proposition_7_averaging
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:46.689938+00:00
-- url     : https://prove2.me/submissions/db75f8f9-3d4a-4026-9b98-c463c42dd7aa

import Theorems.hex_0a.hex_8e.Thm_IDPDilation_observation_5

open FourBlockIP.FPT

/-- Cyclic windows of length `p` in `Fin K`. -/
def p7aW {K : ℕ} [NeZero K] (p : ℕ) (c : Fin K) : Finset (Fin K) :=
  Finset.univ.filter fun i => ((i - c : Fin K) : ℕ) < p

lemma p7aW_card {K : ℕ} [NeZero K] (p : ℕ) (hp : p ≤ K) (c : Fin K) : (p7aW p c).card = p := by
  have : (p7aW p c).card = (Finset.univ.filter fun d : Fin K => (d : ℕ) < p).card := by
    apply Finset.card_bij (fun i _ => i - c)
    · intro i hi; simpa [p7aW] using hi
    · intro i _ j _ h; simpa using h
    · intro d hd; exact ⟨d + c, by simpa [p7aW] using hd, by simp⟩
  rw [this, Fin.card_filter_val_lt]; omega

lemma p7aW_count {K : ℕ} [NeZero K] (p : ℕ) (hp : p ≤ K) (i : Fin K) :
    (Finset.univ.filter fun c : Fin K => i ∈ p7aW p c).card = p := by
  have : (Finset.univ.filter fun c : Fin K => i ∈ p7aW p c).card =
      (Finset.univ.filter fun d : Fin K => (d : ℕ) < p).card := by
    apply Finset.card_bij (fun c _ => i - c)
    · intro c hc; simpa [p7aW] using hc
    · intro c _ c' _ h; simpa using h
    · intro d hd; exact ⟨i - d, by simpa [p7aW] using hd, by simp⟩
  rw [this, Fin.card_filter_val_lt]; omega

lemma p7aW_double {K : ℕ} [NeZero K] (p : ℕ) (hp : p ≤ K) (v : Fin K → ℤ) :
    ∑ c, ∑ i ∈ p7aW p c, v i = (p : ℤ) * ∑ i, v i := by
  classical
  have h1 : ∀ c : Fin K, ∑ i ∈ p7aW p c, v i = ∑ i, if i ∈ p7aW p c then v i else 0 := by
    intro c; rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, p7aW_count p hp i, nsmul_eq_mul, mul_comm]

/-- The per-coordinate convexity estimate behind (8)–(9). -/
lemma p7a_coord {K : ℕ} [NeZero K] (p : ℕ) (hp : p ≤ K) (gj : ℝ → ℝ)
    (hgj : ConvexOn ℝ Set.univ gj) (a bB : ℤ) (v : Fin K → ℤ)
    (hconf : ∀ i, 0 ≤ v i * (bB - a)) (hv : ∀ i, |v i| ≤ |bB - a|)
    (hsum : ∑ i, v i = bB - a) :
    ∑ c, gj ((a + ∑ i ∈ p7aW p c, v i : ℤ) : ℝ) ≤
      ((K : ℝ) - p) * gj (a : ℝ) + (p : ℝ) * gj (bB : ℝ) := by
  classical
  by_cases hy : bB - a = 0
  · have hv0 : ∀ i, v i = 0 := fun i => abs_nonpos_iff.mp (by simpa [hy] using hv i)
    have hab : bB = a := by linarith
    simp only [hv0, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hab]
    ring_nf; rfl
  · set y : ℝ := ((bB - a : ℤ) : ℝ) with hydef
    have hy0 : y ≠ 0 := by simp [hydef]; exact_mod_cast hy
    have hy2 : 0 < y * y := mul_self_pos.mpr hy0
    let t : Fin K → ℤ := fun c => ∑ i ∈ p7aW p c, v i
    let μ : Fin K → ℝ := fun c => (t c : ℝ) / y
    have ht1 : ∀ c, 0 ≤ (t c : ℝ) * y := by
      intro c
      have : 0 ≤ t c * (bB - a) := by
        simp only [t, Finset.sum_mul]; exact Finset.sum_nonneg fun i _ => hconf i
      simp only [hydef]; exact_mod_cast this
    have ht2 : ∀ c, 0 ≤ (y - t c) * y := by
      intro c
      have hs := Finset.sum_sdiff (s₁ := p7aW p c) (s₂ := Finset.univ) (f := v)
        (Finset.subset_univ _)
      have : 0 ≤ ((bB - a) - t c) * (bB - a) := by
        have e : (bB - a) - t c = ∑ i ∈ Finset.univ \ p7aW p c, v i := by
          simp only [t]; rw [← hsum]; linarith
        rw [e, Finset.sum_mul]; exact Finset.sum_nonneg fun i _ => hconf i
      have h' : (0:ℝ) ≤ (((bB - a - t c) * (bB - a) : ℤ) : ℝ) := by exact_mod_cast this
      simp only [hydef]; push_cast at h' ⊢; linarith
    have hμ0 : ∀ c, 0 ≤ μ c := by
      intro c; simp only [μ]
      have : (t c : ℝ) / y = (t c : ℝ) * y / (y * y) := by field_simp
      rw [this]; exact div_nonneg (ht1 c) hy2.le
    have hμ1 : ∀ c, 0 ≤ 1 - μ c := by
      intro c; simp only [μ]
      have : 1 - (t c : ℝ) / y = (y - t c) * y / (y * y) := by field_simp
      rw [this]; exact div_nonneg (ht2 c) hy2.le
    have hpt : ∀ c, ((a + t c : ℤ) : ℝ) = (1 - μ c) * a + μ c * bB := by
      intro c; simp only [μ]
      have : (bB : ℝ) - a = y := by simp [hydef]
      rw [show (1 - (t c : ℝ) / y) * a + (t c : ℝ) / y * bB = a + (t c : ℝ) / y * (bB - a) by ring,
        this, div_mul_cancel₀ _ hy0]
      push_cast; ring
    have hstep : ∀ c, gj ((a + t c : ℤ) : ℝ) ≤ (1 - μ c) * gj a + μ c * gj bB := by
      intro c; rw [hpt c]
      exact hgj.2 (Set.mem_univ _) (Set.mem_univ _) (hμ1 c) (hμ0 c) (by ring)
    have hμsum : ∑ c, μ c = p := by
      simp only [μ, ← Finset.sum_div]
      have : (∑ c, (t c : ℝ)) = p * y := by
        have := p7aW_double p hp v
        simp only [t]; rw [hsum] at this; simp only [hydef]; exact_mod_cast this
      rw [this]; field_simp
    calc ∑ c, gj ((a + ∑ i ∈ p7aW p c, v i : ℤ) : ℝ) = ∑ c, gj ((a + t c : ℤ) : ℝ) := rfl
      _ ≤ ∑ c, ((1 - μ c) * gj a + μ c * gj bB) := Finset.sum_le_sum fun c _ => hstep c
      _ = (K : ℝ) * gj a - (∑ c, μ c) * gj a + (∑ c, μ c) * gj bB := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
          simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ((K : ℝ) - p) * gj (a : ℝ) + (p : ℝ) * gj (bB : ℝ) := by rw [hμsum]; ring

theorem solution (cls : MatrixClass) (M : ℕ) (hM : 0 < M)
    (hIDP : IDPAfterDilation cls M) (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (r zA zB b : Fin m → ℤ) (k p : ℕ) (hk : 0 < k) (hpk : p ≤ k)
    (hb : zB - zA = (k : ℤ) • b) (xA xB : Fin n → ℤ)
    (hxA : (fun i => ∑ j, A i j * xA j) = r + (M : ℤ) • zA)
    (hxB : (fun i => ∑ j, A i j * xB j) = r + (M : ℤ) • zB)
    (g : Fin n → ℝ → ℝ) (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) :
    ∃ x : Fin n → ℤ, (fun i => ∑ j, A i j * x j) = r + (M : ℤ) • (zA + (p : ℤ) • b) ∧
      ∑ j, g j (x j) ≤
        (1 - (p : ℝ) / k) * ∑ j, g j (xA j) + ((p : ℝ) / k) * ∑ j, g j (xB j) := by
  classical
  have : NeZero k := ⟨by omega⟩
  set y := xB - xA with hydef
  have hy : (fun i => ∑ j, A i j * y j) = ((k * M : ℕ) : ℤ) • b := by
    funext i
    have h1 := congrFun hxA i; have h2 := congrFun hxB i; have h3 := congrFun hb i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h1 h2 h3 ⊢
    simp only [hydef, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h2]
    push_cast; linear_combination (M : ℤ) * h3
  obtain ⟨xs, hconf, hxsA, hsum⟩ :=
    IDPDilation.observation_5 cls M hM hIDP hcls A hA y k hk b hy
  let xw : Fin k → Fin n → ℤ := fun c => xA + ∑ i ∈ p7aW p c, xs i
  have hfeas : ∀ c, (fun a => ∑ j, A a j * xw c j) = r + (M : ℤ) • (zA + (p : ℤ) • b) := by
    intro c; funext a
    have h1 := congrFun hxA a
    simp only [xw, Pi.add_apply, Finset.sum_apply, mul_add, Finset.sum_add_distrib, h1,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ j, A a j * xs i j = (M : ℤ) * b a := fun i => by
      have := congrFun (hxsA i) a; simpa using this
    simp only [this, Finset.sum_const, p7aW_card p hpk c, nsmul_eq_mul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hcoord : ∀ j, ∑ c, g j (xw c j : ℝ) ≤
      ((k : ℝ) - p) * g j (xA j) + (p : ℝ) * g j (xB j) := by
    intro j
    have := p7a_coord p hpk (g j) (hg j) (xA j) (xB j) (fun i => xs i j)
      (fun i => by simpa [hydef] using (hconf i j).1)
      (fun i => by simpa [hydef] using (hconf i j).2)
      (by have := congrFun hsum j; simpa [hydef, Finset.sum_apply] using this)
    simpa [xw, Finset.sum_apply] using this
  have htot : ∑ c, ∑ j, g j (xw c j : ℝ) ≤
      ((k : ℝ) - p) * ∑ j, g j (xA j) + (p : ℝ) * ∑ j, g j (xB j) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hcoord j
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  by_contra hcon
  push Not at hcon
  have hlt : ∀ c, (1 - (p : ℝ) / k) * ∑ j, g j (xA j) + ((p : ℝ) / k) * ∑ j, g j (xB j) <
      ∑ j, g j (xw c j : ℝ) := fun c => hcon (xw c) (hfeas c)
  have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun c _ => hlt c)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have e : (k : ℝ) * ((1 - (p : ℝ) / k) * ∑ j, g j (xA j) + ((p : ℝ) / k) * ∑ j, g j (xB j)) =
      ((k : ℝ) - p) * ∑ j, g j (xA j) + (p : ℝ) * ∑ j, g j (xB j) := by
    field_simp
  linarith
