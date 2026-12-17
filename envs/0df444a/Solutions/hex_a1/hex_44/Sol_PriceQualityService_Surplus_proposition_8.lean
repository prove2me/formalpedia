-- Prove2me | solution 1 for PriceQualityService.Surplus.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:32:04.614018+00:00
-- url     : https://prove2.me/submissions/761d02ee-7dad-400f-8106-ac9f9e01c416

import Mathlib
import Definitions.hex_0c.hex_5f.Def_PriceQualityService_Surplus_Problems

open PriceQualityService.Surplus PriceQualityService.Joint Finset

noncomputable def pqsPv {N : ℕ} (α a b c s q : Fin N → ℝ) (i : Fin N) (τ : ℝ) : ℝ :=
  α i * q i - c i * q i ^ 2 + τ * (s i - (a i - b i * q i))

open Classical in
noncomputable def pqsT {N : ℕ} (a b s q : Fin N → ℝ) (ts tl : ℝ) (i : Fin N) : ℝ :=
  if (b i < 0 ∧ q i ≥ (a i - s i) / b i) ∨ (b i = 0 ∧ ¬ a i ≤ s i) ∨
      (0 < b i ∧ ¬ ((a i - s i) / b i ≤ q i ∧ q i ≤ a i / b i)) then ts else tl

lemma pqs8_attr {N : ℕ} (α a b c s p q t : Fin N → ℝ) (i : Fin N) :
    attraction α s p q t i = Real.exp (pqsPv α a b c s q i (t i) - markup a b c p q t i) := by
  simp only [attraction, pqsPv, markup]; congr 1; ring

lemma pqs8_expsplit (v r : ℝ) : Real.exp (v - r - 1) = Real.exp v * Real.exp (-(r + 1)) := by
  rw [← Real.exp_add]; ring_nf

lemma pqs8_ineq_eq (u : ℝ) (h : u = Real.exp (u - 1)) : u = 1 := by
  by_contra hne
  have := Real.add_one_lt_exp (x := u - 1) (by intro h'; apply hne; linarith)
  linarith

lemma pqs8_e1 (v m r : ℝ) :
    Real.exp v * Real.exp (-(r + 1)) = Real.exp (m - r - 1) * Real.exp (v - m) := by
  rw [← Real.exp_add, ← Real.exp_add]; ring_nf

lemma pqs8_term (v m r : ℝ) :
    (m - r) * Real.exp (v - m) ≤ Real.exp v * Real.exp (-(r + 1)) := by
  have h := Real.add_one_le_exp (m - r - 1)
  rw [pqs8_e1 v m r]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

lemma pqs8_term_eq (v m r : ℝ)
    (h : (m - r) * Real.exp (v - m) = Real.exp v * Real.exp (-(r + 1))) : m = r + 1 := by
  rw [pqs8_e1 v m r] at h
  have h2 := mul_right_cancel₀ (Real.exp_pos (v - m)).ne' h
  have := pqs8_ineq_eq (m - r) h2
  linarith

lemma pqs8_decomp {N : ℕ} (S : Finset (Fin N)) (x m e Y : Fin N → ℝ) (E r : ℝ)
    (hr : r = ∑ i, Y i * E) :
    r * (1 + ∑ j ∈ S, x j) - ∑ i ∈ S, m i * x i
      = ∑ i ∈ S, (e i * E - (m i - r) * x i) + ∑ i ∈ S, (Y i - e i) * E
        + ∑ i ∈ univ \ S, Y i * E := by
  have hsplit := Finset.sum_sdiff (f := fun i => Y i * E) (Finset.subset_univ S)
  have h1 : ∑ i ∈ S, (e i * E - (m i - r) * x i) + ∑ i ∈ S, (Y i - e i) * E
      = ∑ i ∈ S, (Y i * E - m i * x i + r * x i) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  have h2 : ∑ i ∈ S, (Y i * E - m i * x i + r * x i)
      = ∑ i ∈ S, Y i * E - ∑ i ∈ S, m i * x i + r * ∑ i ∈ S, x i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [h1, h2]
  linarith

lemma pqs8_root_exists (y : ℝ) (hy : 0 ≤ y) : ∃ r, 0 ≤ r ∧ r * Real.exp (r + 1) = y := by
  have hc : ContinuousOn (fun r : ℝ => r * Real.exp (r + 1)) (Set.Icc 0 y) := by fun_prop
  have h := intermediate_value_Icc hy hc
  have hmem : y ∈ Set.Icc ((fun r : ℝ => r * Real.exp (r + 1)) 0)
      ((fun r : ℝ => r * Real.exp (r + 1)) y) := by
    have : 1 ≤ Real.exp (y + 1) := Real.one_le_exp (by linarith)
    constructor
    · simp only [zero_mul]; exact hy
    · show y ≤ y * Real.exp (y + 1); nlinarith
  obtain ⟨r, hr, hfr⟩ := h hmem
  exact ⟨r, hr.1, hfr⟩

lemma pqs8_f_strict {r r' : ℝ} (hr0 : 0 ≤ r) (h : r < r') :
    r * Real.exp (r + 1) < r' * Real.exp (r' + 1) := by
  have he : Real.exp (r + 1) < Real.exp (r' + 1) := Real.exp_lt_exp.mpr (by linarith)
  calc r * Real.exp (r + 1) ≤ r * Real.exp (r' + 1) := mul_le_mul_of_nonneg_left he.le hr0
    _ < r' * Real.exp (r' + 1) := mul_lt_mul_of_pos_right h (Real.exp_pos _)

/-- The sign of the slope decides the duration. -/
lemma pqs8_slope {N : ℕ} (a b s q : Fin N → ℝ) (ts tl : ℝ)
    (hq : ∀ i, 0 < b i → q i ≤ a i / b i) (i : Fin N) :
    (pqsT a b s q ts tl i = ts ∧ s i - (a i - b i * q i) ≤ 0) ∨
      (pqsT a b s q ts tl i = tl ∧ 0 ≤ s i - (a i - b i * q i)) := by
  unfold pqsT
  split_ifs with hcond
  · left; refine ⟨rfl, ?_⟩
    rcases hcond with ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩
    · rw [ge_iff_le, div_le_iff_of_neg hb] at h; linarith
    · rw [hb]; push Not at h; linarith
    · have hqi := hq i hb
      have h' : ¬ (a i - s i) / b i ≤ q i := fun h1 => h ⟨h1, hqi⟩
      push Not at h'
      rw [lt_div_iff₀ hb] at h'; linarith
  · right; refine ⟨rfl, ?_⟩
    push Not at hcond
    obtain ⟨h1, h2, h3⟩ := hcond
    rcases lt_trichotomy (b i) 0 with hb | hb | hb
    · have := h1 hb; rw [lt_div_iff_of_neg hb] at this; linarith
    · have := h2 hb; rw [hb]; linarith
    · have := (h3 hb).1; rw [div_le_iff₀ hb] at this; linarith

lemma pqs8_max {N : ℕ} (α a b c s q : Fin N → ℝ) (ts tl : ℝ)
    (hq : ∀ i, 0 < b i → q i ≤ a i / b i) (i : Fin N) (τ : ℝ) (hτ : τ ∈ Set.Icc ts tl) :
    pqsPv α a b c s q i τ ≤ pqsPv α a b c s q i (pqsT a b s q ts tl i) := by
  unfold pqsPv
  rcases pqs8_slope a b s q ts tl hq i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; nlinarith [hτ.1]
  · rw [h1]; nlinarith [hτ.2]

theorem solution {N : ℕ} (α a b c s : Fin N → ℝ) (ts tl : ℝ)
    (hc : ∀ i, 0 < c i) (hts : ts ≤ tl) (q : Fin N → ℝ)
    (hq : ∀ i, 0 < b i → q i ≤ a i / b i) :
    ∃ (rStar : ℝ) (tStar : Fin N → ℝ),
      (∀ i, b i = 0 →
        (a i ≤ s i → tStar i = tl) ∧ (¬ a i ≤ s i → tStar i = ts)) ∧
      (∀ i, 0 < b i →
        ((a i - s i) / b i ≤ q i ∧ q i ≤ a i / b i → tStar i = tl) ∧
        (¬ ((a i - s i) / b i ≤ q i ∧ q i ≤ a i / b i) → tStar i = ts)) ∧
      (∀ i, b i < 0 →
        (q i ≥ (a i - s i) / b i → tStar i = ts) ∧ (¬ q i ≥ (a i - s i) / b i → tStar i = tl)) ∧
      rStar = ∑ i, Real.exp (α i * q i - c i * q i ^ 2
          + tStar i * (s i - (a i - b i * q i)) - rStar - 1) ∧
      (∀ r : ℝ, r = ∑ i, Real.exp (α i * q i - c i * q i ^ 2
          + tStar i * (s i - (a i - b i * q i)) - r - 1) → r = rStar) ∧
      IsOfferOptimal α a b c s ts tl q Finset.univ
        (fun i => 1 + rStar + c i * q i ^ 2 + tStar i * (a i - b i * q i)) tStar ∧
      offerProfit α a b c s Finset.univ
        (fun i => 1 + rStar + c i * q i ^ 2 + tStar i * (a i - b i * q i)) q tStar = rStar ∧
      ∀ (S : Finset (Fin N)) (p t : Fin N → ℝ), IsOfferOptimal α a b c s ts tl q S p t →
        S = Finset.univ ∧ offerProfit α a b c s S p q t = rStar ∧
        (∀ i, p i = 1 + rStar + c i * q i ^ 2 + t i * (a i - b i * q i)) ∧
        rStar = ∑ i, Real.exp (α i * q i - c i * q i ^ 2
          + t i * (s i - (a i - b i * q i)) - rStar - 1) := by
  set tStar : Fin N → ℝ := pqsT a b s q ts tl with htStar
  set Y : Fin N → ℝ := fun i => Real.exp (pqsPv α a b c s q i (tStar i)) with hY
  have hYpos : ∀ i, 0 < Y i := fun i => Real.exp_pos _
  have hy0 : 0 ≤ ∑ i, Y i := Finset.sum_nonneg (fun i _ => (hYpos i).le)
  obtain ⟨r, hr0, hr⟩ := pqs8_root_exists _ hy0
  -- sums of the displayed form
  have hform : ∀ (τ : Fin N → ℝ) (r' : ℝ), ∑ i, Real.exp (α i * q i - c i * q i ^ 2
      + τ i * (s i - (a i - b i * q i)) - r' - 1)
      = ∑ i, Real.exp (pqsPv α a b c s q i (τ i)) * Real.exp (-(r' + 1)) := by
    intro τ r'; apply Finset.sum_congr rfl; intro i _; exact pqs8_expsplit _ _
  have hrE : r = ∑ i, Y i * Real.exp (-(r + 1)) := by
    rw [← Finset.sum_mul, ← hr, mul_assoc, ← Real.exp_add]; simp
  have hEpos : 0 < Real.exp (-(r + 1)) := Real.exp_pos _
  have htfeas : ∀ i, tStar i ∈ Set.Icc ts tl := by
    intro i; show pqsT a b s q ts tl i ∈ Set.Icc ts tl
    rcases pqs8_slope a b s q ts tl hq i with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rw [h1] <;> constructor <;> linarith
  -- upper bound on every feasible offer profit, via the decomposition
  have hD : ∀ (S : Finset (Fin N)) (p t : Fin N → ℝ),
      0 < 1 + ∑ j ∈ S, attraction α s p q t j := by
    intro S p t
    have := Finset.sum_nonneg (fun j (_ : j ∈ S) => (Real.exp_pos (α j * q j - p j + t j * s j)).le)
    simp only [attraction]; linarith
  have hprof : ∀ (S : Finset (Fin N)) (p t : Fin N → ℝ), offerProfit α a b c s S p q t
      = (∑ i ∈ S, markup a b c p q t i * attraction α s p q t i) /
        (1 + ∑ j ∈ S, attraction α s p q t j) := by
    intro S p t; rw [offerProfit, Finset.sum_div]
  have hdec := fun (S : Finset (Fin N)) (p t : Fin N → ℝ) =>
    pqs8_decomp S (attraction α s p q t) (markup a b c p q t)
      (fun i => Real.exp (pqsPv α a b c s q i (t i))) Y (Real.exp (-(r + 1))) r hrE
  have hA1 : ∀ (p t : Fin N → ℝ) (i : Fin N), 0 ≤
      Real.exp (pqsPv α a b c s q i (t i)) * Real.exp (-(r + 1))
        - (markup a b c p q t i - r) * attraction α s p q t i := by
    intro p t i; rw [pqs8_attr α a b c s p q t i]; linarith [pqs8_term (pqsPv α a b c s q i (t i)) (markup a b c p q t i) r]
  have hA2 : ∀ (t : Fin N → ℝ), (∀ i, t i ∈ Set.Icc ts tl) → ∀ i,
      0 ≤ (Y i - Real.exp (pqsPv α a b c s q i (t i))) * Real.exp (-(r + 1)) := by
    intro t ht i
    apply mul_nonneg _ hEpos.le
    have := Real.exp_le_exp.mpr (pqs8_max α a b c s q ts tl hq i (t i) (ht i))
    simp only [hY, htStar]; linarith
  have hA3 : ∀ i, 0 ≤ Y i * Real.exp (-(r + 1)) := fun i => (mul_pos (hYpos i) hEpos).le
  have hbound : ∀ (S : Finset (Fin N)) (p t : Fin N → ℝ), (∀ i, t i ∈ Set.Icc ts tl) →
      offerProfit α a b c s S p q t ≤ r := by
    intro S p t ht
    rw [hprof, div_le_iff₀ (hD S p t)]
    have h := hdec S p t
    have s1 := Finset.sum_nonneg (fun i (_ : i ∈ S) => hA1 p t i)
    have s2 := Finset.sum_nonneg (fun i (_ : i ∈ S) => hA2 t ht i)
    have s3 := Finset.sum_nonneg (fun i (_ : i ∈ univ \ S) => hA3 i)
    linarith
  -- the candidate attains r
  set pStar : Fin N → ℝ := fun i => 1 + r + c i * q i ^ 2 + tStar i * (a i - b i * q i) with hpStar
  have hattain : offerProfit α a b c s Finset.univ pStar q tStar = r := by
    have hm : ∀ i, markup a b c pStar q tStar i = r + 1 := by
      intro i; simp only [markup, hpStar]; ring
    have hx : ∀ i, attraction α s pStar q tStar i = Y i * Real.exp (-(r + 1)) := by
      intro i; rw [pqs8_attr α a b c s pStar q tStar i, hm, hY, ← Real.exp_add]; ring_nf
    have hS : ∑ j, attraction α s pStar q tStar j = r := by
      simp_rw [hx]; exact hrE.symm
    rw [offerProfit]
    simp_rw [hm]
    rw [← Finset.sum_div, ← Finset.mul_sum, hS]
    have h1 : (1 : ℝ) + r ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨r, tStar, ?_, ?_, ?_, ?_, ?_, ?_, hattain, ?_⟩
  · intro i hb
    constructor
    · intro h; simp only [htStar, pqsT]; rw [if_neg]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩)
      · linarith
      · exact h2 h
      · linarith
    · intro h; simp only [htStar, pqsT]; rw [if_pos]; exact Or.inr (Or.inl ⟨hb, h⟩)
  · intro i hb
    constructor
    · intro h; simp only [htStar, pqsT]; rw [if_neg]
      rintro (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h3⟩)
      · linarith
      · linarith
      · exact h3 h
    · intro h; simp only [htStar, pqsT]; rw [if_pos]; exact Or.inr (Or.inr ⟨hb, h⟩)
  · intro i hb
    constructor
    · intro h; simp only [htStar, pqsT]; rw [if_pos]; exact Or.inl ⟨hb, h⟩
    · intro h; simp only [htStar, pqsT]; rw [if_neg]
      rintro (⟨_, h1⟩ | ⟨h2, _⟩ | ⟨h3, _⟩)
      · exact h h1
      · linarith
      · linarith
  · rw [hform]; exact hrE
  · intro r' hr'
    rw [hform, ← Finset.sum_mul] at hr'
    have hr'0 : 0 ≤ r' := by rw [hr']; exact mul_nonneg hy0 (Real.exp_pos _).le
    have hr'f : r' * Real.exp (r' + 1) = ∑ i, Y i := by
      calc r' * Real.exp (r' + 1)
          = (∑ i, Real.exp (pqsPv α a b c s q i (tStar i))) * Real.exp (-(r' + 1))
              * Real.exp (r' + 1) := by rw [← hr']
        _ = ∑ i, Y i := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rcases lt_trichotomy r' r with h | h | h
    · have := pqs8_f_strict hr'0 h; linarith
    · exact h
    · have := pqs8_f_strict hr0 h; linarith
  · refine ⟨htfeas, fun S' p' t' ht' => ?_⟩
    rw [hattain]; exact hbound S' p' t' ht'
  · intro S p t ⟨ht, hopt⟩
    have hge := hopt Finset.univ pStar tStar htfeas
    rw [hattain] at hge
    have hle := hbound S p t ht
    have heq : offerProfit α a b c s S p q t = r := le_antisymm hle hge
    have h0 : r * (1 + ∑ j ∈ S, attraction α s p q t j)
        - ∑ i ∈ S, markup a b c p q t i * attraction α s p q t i = 0 := by
      have := heq; rw [hprof, div_eq_iff (hD S p t).ne'] at this; linarith
    have h := hdec S p t
    have s1 := Finset.sum_nonneg (fun i (_ : i ∈ S) => hA1 p t i)
    have s2 := Finset.sum_nonneg (fun i (_ : i ∈ S) => hA2 t ht i)
    have s3 := Finset.sum_nonneg (fun i (_ : i ∈ univ \ S) => hA3 i)
    have z1 : ∑ i ∈ S, (Real.exp (pqsPv α a b c s q i (t i)) * Real.exp (-(r + 1))
        - (markup a b c p q t i - r) * attraction α s p q t i) = 0 := by linarith
    have z2 : ∑ i ∈ S, (Y i - Real.exp (pqsPv α a b c s q i (t i))) * Real.exp (-(r + 1)) = 0 := by
      linarith
    have z3 : ∑ i ∈ univ \ S, Y i * Real.exp (-(r + 1)) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hA1 p t i)] at z1
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hA2 t ht i)] at z2
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hA3 i)] at z3
    have hSu : S = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro i; by_contra hi
      have := z3 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
      linarith [hA3 i, mul_pos (hYpos i) hEpos]
    subst hSu
    refine ⟨rfl, heq, ?_, ?_⟩
    · intro i
      have h1 := z1 i (Finset.mem_univ i)
      rw [pqs8_attr α a b c s p q t i] at h1
      have := pqs8_term_eq (pqsPv α a b c s q i (t i)) (markup a b c p q t i) r (by linarith)
      simp only [markup] at this; linarith
    · rw [hform]
      refine hrE.trans (Finset.sum_congr rfl ?_); intro i _
      have h2 := z2 i (Finset.mem_univ i)
      have := (mul_eq_zero.mp h2).resolve_right hEpos.ne'
      linarith
