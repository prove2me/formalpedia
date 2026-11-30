-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_margin_cost_exponential_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:45:58.583431+00:00
-- url     : https://prove2.me/submissions/4f09ea89-08e8-4bd5-9136-24bcc53d69ab

import Mathlib
import Definitions.hex_f8.hex_7a.Def_FoundationsML_Boosting_AdaBoostEnsemble
import Definitions.hex_ef.hex_9b.Def_FoundationsML_Boosting_AdaBoostEpsilon

-- Auxiliary lemmas adapted from the accepted proof of FoundationsML.Boosting.adaboost_empirical_error_bound_v2
namespace KPAEAux
open FoundationsML.Boosting

theorem dist_formula {X : Type*} {m : ℕ} (S : Fin m → X) (y : Fin m → ℝ) (h : ℕ → X → ℝ)
    (t : ℕ) (i : Fin m) :
    AdaBoostDist S y h t i = Real.exp (-(y i * AdaBoostEnsemble S y h t (S i))) /
      ((m : ℝ) * ∏ s ∈ Finset.range t, AdaBoostNormalizer (AdaBoostEpsilon S y h s)) := by
  induction t with
  | zero => simp [AdaBoostDist, AdaBoostEnsemble]
  | succ t ih =>
    show AdaBoostDist S y h t i * Real.exp (-AdaBoostAlpha (AdaBoostEpsilon S y h t) * y i * h t (S i))
      / AdaBoostNormalizer (AdaBoostEpsilon S y h t) = _
    rw [ih, Finset.prod_range_succ, div_mul_eq_mul_div, div_div, ← mul_assoc, ← Real.exp_add]
    congr 2
    simp only [AdaBoostEnsemble, Finset.sum_range_succ]
    ring

theorem normalizer_eq (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    (1 - ε) * Real.exp (-AdaBoostAlpha ε) + ε * Real.exp (AdaBoostAlpha ε) = AdaBoostNormalizer ε := by
  have hu : 0 < (1 - ε) / ε := div_pos (by linarith) h0
  have hsq : Real.exp (AdaBoostAlpha ε) ^ 2 = (1 - ε) / ε := by
    rw [← Real.exp_nat_mul, AdaBoostAlpha]; push_cast
    rw [show (2:ℝ) * (1 / 2 * Real.log ((1 - ε) / ε)) = Real.log ((1 - ε) / ε) by ring,
      Real.exp_log hu]
  rw [Real.exp_neg]
  have hapos := Real.exp_pos (AdaBoostAlpha ε)
  set a := Real.exp (AdaBoostAlpha ε) with ha
  have hp : 0 ≤ ε * (1 - ε) := by nlinarith
  have e1 : ε * a = Real.sqrt (ε * (1 - ε)) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq hp (by positivity)]
    have : a * a = (1 - ε) / ε := by rw [← hsq]; ring
    field_simp at this ⊢; nlinarith [this]
  have e2 : (1 - ε) * a⁻¹ = Real.sqrt (ε * (1 - ε)) := by
    rw [← e1]; field_simp
    have : a ^ 2 * ε = 1 - ε := by rw [hsq]; field_simp
    linarith
  rw [e1, e2, AdaBoostNormalizer]; ring

theorem eps_bounds {X : Type*} {m : ℕ} (D : Fin m → ℝ) (S : Fin m → X) (y : Fin m → ℝ) (g : X → ℝ)
    (hD : ∀ i, 0 ≤ D i) (hs : ∑ i, D i = 1) :
    0 ≤ WeightedError D S y g ∧ WeightedError D S y g ≤ 1 := by
  unfold WeightedError
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hD i) (by split_ifs <;> norm_num)
  · rw [← hs]; exact Finset.sum_le_sum fun i _ => by
      have := hD i; split_ifs <;> nlinarith

theorem step {X : Type*} {m : ℕ} (S : Fin m → X) (y : Fin m → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (h : ℕ → X → ℝ) (t : ℕ) (hh : ∀ x, h t x = 1 ∨ h t x = -1)
    (hD : ∀ i, 0 ≤ AdaBoostDist S y h t i) (hs : ∑ i, AdaBoostDist S y h t i = 1)
    (h0 : AdaBoostEpsilon S y h t ≠ 0) (h1 : AdaBoostEpsilon S y h t ≠ 1) :
    (∀ i, 0 ≤ AdaBoostDist S y h (t + 1) i) ∧ ∑ i, AdaBoostDist S y h (t + 1) i = 1 := by
  obtain ⟨e0, e1⟩ := eps_bounds (AdaBoostDist S y h t) S y (h t) hD hs
  have e0' : 0 < AdaBoostEpsilon S y h t := lt_of_le_of_ne e0 (Ne.symm h0)
  have e1' : AdaBoostEpsilon S y h t < 1 := lt_of_le_of_ne e1 h1
  have hZ := normalizer_eq _ e0' e1'
  set ε := AdaBoostEpsilon S y h t with hε
  set α := AdaBoostAlpha ε
  have hZpos : 0 < AdaBoostNormalizer ε := by
    rw [← hZ]; have := Real.exp_pos α; have := Real.exp_pos (-α); positivity
  have hdef : ∀ i, AdaBoostDist S y h (t + 1) i =
      AdaBoostDist S y h t i * Real.exp (-α * y i * h t (S i)) / AdaBoostNormalizer ε := fun i => rfl
  have key : ∀ i, AdaBoostDist S y h t i * Real.exp (-α * y i * h t (S i)) =
      AdaBoostDist S y h t i * Real.exp (-α) + (Real.exp α - Real.exp (-α)) *
        (AdaBoostDist S y h t i * (if h t (S i) = y i then 0 else 1)) := by
    intro i
    rcases hy i with h' | h' <;> rcases hh (S i) with h'' | h'' <;> rw [h', h''] <;> norm_num <;> ring_nf
  refine ⟨fun i => ?_, ?_⟩
  · rw [hdef]; have := hD i; positivity
  · simp_rw [hdef, ← Finset.sum_div, key, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hs]
    rw [div_eq_one_iff_eq hZpos.ne', ← hZ]
    have : ∑ i, AdaBoostDist S y h t i * (if h t (S i) = y i then 0 else 1) = ε := rfl
    rw [this]; ring

theorem invariant {X : Type*} {m : ℕ} (hm : 0 < m)
    (S : Fin m → X) (y : Fin m → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (T : ℕ) (h : ℕ → X → ℝ) (hh : ∀ t < T, ∀ x, h t x = 1 ∨ h t x = -1)
    (hne : ∀ t < T, AdaBoostEpsilon S y h t ≠ 0 ∧ AdaBoostEpsilon S y h t ≠ 1) :
    ∀ t ≤ T, (∀ i, 0 ≤ AdaBoostDist S y h t i) ∧ ∑ i, AdaBoostDist S y h t i = 1 := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun i => by simp [AdaBoostDist], ?_⟩
    simp [AdaBoostDist]; field_simp
  | succ t ih =>
    intro ht
    obtain ⟨a, b⟩ := ih (by omega)
    exact step S y hy h t (hh t (by omega)) a b (hne t (by omega)).1 (hne t (by omega)).2


end KPAEAux

open FoundationsML.Boosting KPAEAux in
theorem solution {X : Type} {m : ℕ} (hm : 0 < m) (S : Fin m → X) (y : Fin m → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (T : ℕ) (h : ℕ → X → ℝ)
    (hh : ∀ t < T, ∀ x, h t x = 1 ∨ h t x = -1)
    (hε : ∀ t < T, 0 < AdaBoostEpsilon S y h t ∧ AdaBoostEpsilon S y h t ≤ 1 / 2) :
    let A := ∑ t ∈ Finset.range T, AdaBoostAlpha (AdaBoostEpsilon S y h t)
    let δ := min (1 / A) 1
    let φ : ℝ → ℝ := fun u => Real.exp (-max u 0)
    (Antitone φ ∧ (∀ u, u ≤ 0 → 1 ≤ φ u) ∧ (∀ u v, |φ u - φ v| ≤ |u - v|) ∧
        ∀ u, φ u ≤ Real.exp (-u)) ∧
      (1 / (m : ℝ)) * ∑ i, φ (y i * (AdaBoostEnsemble S y h T (S i) / A) / δ) ≤
        (1 / (m : ℝ)) * ∑ i, Real.exp (-(y i * AdaBoostEnsemble S y h T (S i))) ∧
      (1 / (m : ℝ)) * ∑ i, Real.exp (-(y i * AdaBoostEnsemble S y h T (S i))) =
        ∏ t ∈ Finset.range T,
          2 * Real.sqrt (AdaBoostEpsilon S y h t * (1 - AdaBoostEpsilon S y h t)) ∧
      A = Real.log (∏ t ∈ Finset.range T,
          Real.sqrt ((1 - AdaBoostEpsilon S y h t) / AdaBoostEpsilon S y h t)) := by
  intro A δ φ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hne : ∀ t < T, AdaBoostEpsilon S y h t ≠ 0 ∧ AdaBoostEpsilon S y h t ≠ 1 := fun t ht =>
    ⟨(hε t ht).1.ne', by linarith [(hε t ht).2]⟩
  -- properties of φ
  have hanti : Antitone φ := fun u v huv =>
    Real.exp_le_exp.2 (neg_le_neg (max_le_max huv le_rfl))
  have hφexp : ∀ u, φ u ≤ Real.exp (-u) := fun u =>
    Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _))
  have hlip : ∀ u v, |φ u - φ v| ≤ |u - v| := by
    have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
      intro a b ha hab
      have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
        rw [← Real.exp_add]; ring_nf
      have h2 := Real.add_one_le_exp (-(b - a))
      have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h4 := Real.exp_pos (-a)
      rw [h1]; nlinarith
    intro u v
    refine le_trans ?_ (abs_max_sub_max_le_abs u v 0)
    set a := max u 0; set b := max v 0
    have ha : 0 ≤ a := le_max_right _ _
    have hb : 0 ≤ b := le_max_right _ _
    show |Real.exp (-a) - Real.exp (-b)| ≤ |a - b|
    rcases le_total a b with hab | hab
    · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.2 (neg_le_neg hab)]), abs_of_nonpos (by linarith)]
      linarith [key a b ha hab]
    · rw [abs_of_nonpos (by linarith [Real.exp_le_exp.2 (neg_le_neg hab)]), abs_of_nonneg (by linarith)]
      linarith [key b a hb hab]
  have hind : ∀ u, u ≤ 0 → 1 ≤ φ u := fun u hu => by
    show 1 ≤ Real.exp (-max u 0); rw [max_eq_right hu]; simp
  -- α_t ≥ 0
  have hα : ∀ t ∈ Finset.range T, 0 ≤ AdaBoostAlpha (AdaBoostEpsilon S y h t) := by
    intro t ht
    have ht := Finset.mem_range.mp ht
    obtain ⟨e0, e1⟩ := hε t ht
    unfold AdaBoostAlpha
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    rw [le_div_iff₀ e0]; linarith
  have hA : 0 ≤ A := Finset.sum_nonneg hα
  -- comparison φ(u_i) ≤ exp(-y f)
  have hcomp : ∀ i, φ (y i * (AdaBoostEnsemble S y h T (S i) / A) / δ) ≤
      Real.exp (-(y i * AdaBoostEnsemble S y h T (S i))) := by
    intro i
    set F := AdaBoostEnsemble S y h T (S i) with hF
    refine le_trans ?_ (hφexp _)
    rcases hA.lt_or_eq with hApos | hA0
    · have hδ : A * δ = min 1 A := by
        simp only [δ]
        rcases le_total (1 / A) 1 with hc | hc
        · rw [min_eq_left hc, mul_one_div_cancel hApos.ne', min_eq_left]
          rw [div_le_iff₀ hApos] at hc; linarith
        · rw [min_eq_right hc, mul_one, min_eq_right]
          rw [le_div_iff₀ hApos] at hc; linarith
      have hAδpos : 0 < min 1 A := lt_min one_pos hApos
      have hδne : δ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hδ; linarith
      have e : y i * (F / A) / δ = y i * F / (min 1 A) := by
        rw [← hδ]; field_simp
      rw [e]
      show Real.exp (-max (y i * F / min 1 A) 0) ≤ Real.exp (-max (y i * F) 0)
      apply Real.exp_le_exp.2
      apply neg_le_neg
      rcases le_total 0 (y i * F) with hp | hn
      · apply max_le_max _ le_rfl
        rw [le_div_iff₀ hAδpos]
        exact mul_le_of_le_one_right hp (min_le_left _ _)
      · rw [max_eq_right hn]; exact le_max_right _ _
    · have hall : ∀ t ∈ Finset.range T, AdaBoostAlpha (AdaBoostEpsilon S y h t) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hα).1 hA0.symm
      have hF0 : F = 0 := by
        simp only [hF, AdaBoostEnsemble]
        exact Finset.sum_eq_zero fun t ht => by rw [hall t ht, zero_mul]
      rw [hF0, ← hA0]; simp [φ]
  -- the exponential-loss identity
  have inv := invariant hm S y hy T h hh hne
  have hb : ∀ t < T, 0 ≤ AdaBoostEpsilon S y h t ∧ AdaBoostEpsilon S y h t ≤ 1 := fun t ht =>
    eps_bounds _ S y (h t) (inv t ht.le).1 (inv t ht.le).2
  set P := ∏ s ∈ Finset.range T, AdaBoostNormalizer (AdaBoostEpsilon S y h s) with hP
  have hPpos : 0 < P := by
    apply Finset.prod_pos; intro t ht
    have ht := Finset.mem_range.mp ht
    obtain ⟨e0, e1⟩ := hε t ht
    unfold AdaBoostNormalizer
    have : 0 < AdaBoostEpsilon S y h t * (1 - AdaBoostEpsilon S y h t) := by nlinarith
    positivity
  have hexp : ∀ i, Real.exp (-(y i * AdaBoostEnsemble S y h T (S i))) =
      (m * P) * AdaBoostDist S y h T i := by
    intro i; rw [dist_formula, ← hP]; field_simp
  have hid : (1 / (m : ℝ)) * ∑ i, Real.exp (-(y i * AdaBoostEnsemble S y h T (S i))) = P := by
    simp_rw [hexp, ← Finset.mul_sum, (inv T le_rfl).2]; field_simp
  refine ⟨⟨hanti, hind, hlip, hφexp⟩, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcomp i) (by positivity)
  · rw [hid]; rfl
  · rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Real.log_sqrt]
      · unfold AdaBoostAlpha; ring
      · have ht := Finset.mem_range.mp ht
        obtain ⟨e0, e1⟩ := hε t ht
        exact div_nonneg (by linarith) e0.le
    · intro t ht
      have ht := Finset.mem_range.mp ht
      obtain ⟨e0, e1⟩ := hε t ht
      exact (Real.sqrt_pos.2 (div_pos (by linarith) e0)).ne'
