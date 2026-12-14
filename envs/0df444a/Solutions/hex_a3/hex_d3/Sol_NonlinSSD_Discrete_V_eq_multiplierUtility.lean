-- Prove2me | solution 1 for NonlinSSD.Discrete.V_eq_multiplierUtility
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:18.97166+00:00
-- url     : https://prove2.me/submissions/b2613e2b-b07c-4526-a0f5-563fcef8ff7c

import Mathlib
import Definitions.hex_56.hex_66.Def_NonlinSSD_Discrete_Problem

open Finset NonlinSSD.Discrete

-- A single secant gives the slope on the entire piece just left of a,
-- even if this piece extends to minus infinity.
private lemma leftPiece {n : ℕ} {y : Fin n → ℝ} {v : ℝ → ℝ} (hv : InV y v) (a : ℝ) :
    ∃ α : ℝ, (∀ b : ℝ, a < b → (v b - v a) / (b - a) ≤ α) ∧
      ∀ t : ℝ, t ≤ a → (∀ k, y k < a → y k ≤ t) → v t = v a - α * (a - t) := by
  obtain ⟨l, hla, hl⟩ : ∃ l : ℝ, l < a ∧ ∀ k, y k < a → y k ≤ l := by
    let p := univ.filter (fun k => y k < a)
    by_cases hp : p.Nonempty
    · obtain ⟨i, hi, hmax⟩ := p.exists_max_image y hp
      exact ⟨y i, (mem_filter.mp hi).2, fun k hk => hmax k (mem_filter.mpr ⟨mem_univ _, hk⟩)⟩
    · exact ⟨a - 1, sub_lt_self _ zero_lt_one, fun k hk =>
        (hp ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩).elim⟩
  refine ⟨(v a - v l) / (a - l), fun b hab =>
    hv.1.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) hla hab, ?_⟩
  intro t ht hty
  have hma : min l t ≤ a := (min_le_left _ _).trans hla.le
  obtain ⟨m, c, hmc⟩ := hv.2.2.1 (min l t) a hma (fun k hk =>
    (not_le.mpr hk.1) (le_min (hl k hk.2) (hty k hk.2)))
  have ha := hmc a ⟨hma, le_rfl⟩
  have hm : (v a - v l) / (a - l) = m := by
    apply (div_eq_iff (sub_ne_zero.mpr hla.ne')).2
    rw [ha, hmc l ⟨min_le_left _ _, hla.le⟩]
    ring
  rw [hm, ha, hmc t ⟨min_le_right _ _, ht⟩]
  ring

-- The indices in s are an upper segment of the knots. Represent v down
-- to the largest omitted knot, or everywhere when no index is omitted.
private lemma representSegment {n : ℕ} {y : Fin n → ℝ} {v : ℝ → ℝ} (hv : InV y v)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, ∀ j ∉ s, y j < y i) :
    ∃ μ : Fin n → ℝ, (∀ k, 0 ≤ μ k) ∧ ∀ t : ℝ, (∀ k ∉ s, y k ≤ t) →
      v t = -∑ k ∈ s, μ k * max (y k - t) 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hne]
      refine ⟨fun _ => 0, fun _ => le_rfl, fun t ht => ?_⟩
      simpa using hv.2.2.2 t (fun k => ht k (notMem_empty k))
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image y hne
    let a := y i
    let r := s.filter (fun k => a < y k)
    have hr : r ⊂ s := by
      apply (ssubset_iff_of_subset (filter_subset _ _)).2
      exact ⟨i, hi, fun h => (lt_irrefl a) (mem_filter.mp h).2⟩
    have hrest : ∀ k ∉ r, y k ≤ a := by
      intro k hk
      by_cases h : k ∈ s
      · exact le_of_not_gt fun h' => hk (mem_filter.mpr ⟨h, h'⟩)
      · exact (hs i hi k h).le
    obtain ⟨μ, hμ, hrep⟩ := ih r hr (fun j hj k hk =>
      lt_of_le_of_lt (hrest k hk) (mem_filter.mp hj).2)
    obtain ⟨b, hab, hb⟩ : ∃ b : ℝ, a < b ∧ ∀ k ∈ r, b ≤ y k := by
      by_cases h : r.Nonempty
      · obtain ⟨j, hj, hsmall⟩ := r.exists_min_image y h
        exact ⟨y j, (mem_filter.mp hj).2, hsmall⟩
      · exact ⟨a + 1, lt_add_one _, fun k hk => (h ⟨k, hk⟩).elim⟩
    let β := ∑ k ∈ r, μ k
    let c := ∑ k ∈ r, μ k * y k
    have hline (x : ℝ) (hx : x ≤ b) :
        -(∑ k ∈ r, μ k * max (y k - x) 0) = β * x - c := by
      have he (k : Fin n) (hk : k ∈ r) :
          μ k * max (y k - x) 0 = μ k * y k - μ k * x := by
        rw [max_eq_left (sub_nonneg.mpr (hx.trans (hb k hk))), mul_sub]
      rw [sum_congr rfl he, sum_sub_distrib, ← sum_mul, neg_sub]
    have ha : v a = β * a - c := (hrep a hrest).trans (hline a hab.le)
    have hb' : v b = β * b - c :=
      (hrep b fun k hk => (hrest k hk).trans hab.le).trans (hline b le_rfl)
    obtain ⟨α, hα, hleft⟩ := leftPiece hv a
    have hdiff : 0 ≤ α - β := by
      have h := hα b hab
      rw [ha, hb', show β * b - c - (β * a - c) = β * (b - a) by ring,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')] at h
      exact sub_nonneg.mpr h
    -- Place the entire slope drop at i, leaving its duplicates at zero.
    let ν := fun k => (if a < y k then μ k else 0) + (if i = k then α - β else 0)
    refine ⟨ν, fun k => add_nonneg (ite_nonneg (hμ k) le_rfl) (ite_nonneg hdiff le_rfl), ?_⟩
    intro t ht
    have hsum : (∑ k ∈ s, ν k * max (y k - t) 0) =
        (∑ k ∈ r, μ k * max (y k - t) 0) + (α - β) * max (a - t) 0 := by
      dsimp only [ν, r, a]
      rw [sum_filter]
      simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, hi, if_true]
    rw [hsum, neg_add]
    rcases le_total a t with hat | hta
    · rw [max_eq_right (sub_nonpos.mpr hat), mul_zero, neg_zero, add_zero]
      exact hrep t fun k hk => (hrest k hk).trans hat
    · have hty (k : Fin n) (hk : y k < a) : y k ≤ t :=
        ht k (fun h => hk.not_ge (hmin k h))
      rw [max_eq_left (sub_nonneg.mpr hta), hline t (hta.trans hab.le), hleft t hta hty, ha]
      ring

theorem solution {n : ℕ} (y : Fin n → ℝ) (v : ℝ → ℝ) (hv : InV y v) :
    ∃ μ : Fin n → ℝ, (∀ k, 0 ≤ μ k) ∧ ∀ t, v t = multiplierUtility y μ t := by
  obtain ⟨μ, hμ, hrep⟩ := representSegment hv univ (fun _ _ j hj => (hj (mem_univ j)).elim)
  exact ⟨μ, hμ, fun t => hrep t fun k hk => (hk (mem_univ k)).elim⟩
