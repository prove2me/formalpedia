-- Prove2me | solution 1 for KleeWalkup67.FiveStep.adj_iff_common_tight
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:13:33.98947+00:00
-- url     : https://prove2.me/submissions/82584acb-b0a0-4548-98b7-a75aadc3ec12

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_ed.hex_73.Thm_KleeWalkup67_FiveStep_adj_of_extremePoints_faceOf_row

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

lemma finite_slack_radius {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (m : EuclideanSpace ℝ (Fin 2)) (hstrict : ∀ i, ⟪c i, m⟫ < e i) :
    ∃ ε > 0, ∀ y : EuclideanSpace ℝ (Fin 2), ‖y - m‖ < ε → ∀ i, ⟪c i, y⟫ < e i := by
  classical
  by_cases hn : n = 0
  · refine ⟨1, one_pos, fun y _ i => ?_⟩
    exact absurd i.isLt (by simp [hn])
  · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    set r : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun i => (e i - ⟪c i, m⟫) / (‖c i‖ + 1)) with hr
    have hrpos : 0 < r := by
      rw [hr, Finset.lt_inf'_iff]
      intro i hi
      have h1 : 0 < e i - ⟪c i, m⟫ := sub_pos.mpr (hstrict i)
      have h2 : 0 < ‖c i‖ + 1 := by positivity
      exact div_pos h1 h2
    refine ⟨r, hrpos, fun y hy i => ?_⟩
    have hri : (e i - ⟪c i, m⟫) / (‖c i‖ + 1) ≥ r := by
      rw [hr]
      exact Finset.inf'_le (f := fun i => (e i - ⟪c i, m⟫) / (‖c i‖ + 1)) (Finset.mem_univ i)
    have hin1 : |⟪c i, y - m⟫| ≤ ‖c i‖ * ‖y - m‖ := by
      have := abs_real_inner_le_norm (c i) (y - m)
      simpa using this
    have hnorm : ‖y - m‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h2 : ⟪c i, y⟫ = ⟪c i, m⟫ + ⟪c i, y - m⟫ := by
      rw [← inner_add_right]
      congr 1
      abel
    have h3 : ⟪c i, y - m⟫ ≤ ‖c i‖ * ‖y - m‖ := by
      have := (abs_le.mp hin1).2
      exact this
    have h4 : ‖c i‖ * ‖y - m‖ ≤ ‖c i‖ * r := by
      have hc : 0 ≤ ‖c i‖ := norm_nonneg _
      exact mul_le_mul_of_nonneg_left hnorm.le hc
    have h5 : ‖c i‖ * r ≤ (e i - ⟪c i, m⟫) * (‖c i‖ / (‖c i‖ + 1)) := by
      have h6 : r ≤ (e i - ⟪c i, m⟫) / (‖c i‖ + 1) := hri
      have hpos : 0 ≤ ‖c i‖ := norm_nonneg _
      have h7 : ‖c i‖ * r ≤ ‖c i‖ * ((e i - ⟪c i, m⟫) / (‖c i‖ + 1)) :=
        mul_le_mul_of_nonneg_left h6 hpos
      calc ‖c i‖ * r ≤ ‖c i‖ * ((e i - ⟪c i, m⟫) / (‖c i‖ + 1)) := h7
        _ = (e i - ⟪c i, m⟫) * (‖c i‖ / (‖c i‖ + 1)) := by ring
    have h8 : (e i - ⟪c i, m⟫) * (‖c i‖ / (‖c i‖ + 1)) < e i - ⟪c i, m⟫ := by
      have hposv : 0 < e i - ⟪c i, m⟫ := sub_pos.mpr (hstrict i)
      have h9 : ‖c i‖ / (‖c i‖ + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [norm_nonneg (c i)]
      nlinarith
    rw [h2]
    linarith

/-- **Adjacency is sharing a tight row.**  For a bounded 2-dimensional facet
presentation, two vertices are adjacent iff some row is tight at both. -/
theorem adj_iff_common_tight_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e))
    {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e))
    (hw : w ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e)) (hvw : v ≠ w) :
    Hirsch.Adj (Hirsch.Hpoly c e) v w ↔ ∃ i, i ∈ TightSet c e v ∧ i ∈ TightSet c e w := by
  classical
  constructor
  · rintro ⟨_, hext⟩
    by_contra hne
    push_neg at hne
    -- the midpoint
    set m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w with hm
    have hvP : v ∈ Hirsch.Hpoly c e := extremePoints_subset hv
    have hwP : w ∈ Hirsch.Hpoly c e := extremePoints_subset hw
    have hmP : m ∈ Hirsch.Hpoly c e := by
      intro i
      have h1 : ⟪c i, v⟫ ≤ e i := hvP i
      have h2 : ⟪c i, w⟫ ≤ e i := hwP i
      have hcalc : ⟪c i, m⟫ = (1 / 2) * ⟪c i, v⟫ + (1 / 2) * ⟪c i, w⟫ := by
        rw [hm, inner_add_right, inner_smul_right, inner_smul_right]
      rw [hcalc]
      linarith
    have hmstrict : ∀ i, ⟪c i, m⟫ < e i := by
      intro i
      have h1 : ⟪c i, v⟫ ≤ e i := hvP i
      have h2 : ⟪c i, w⟫ ≤ e i := hwP i
      have hcalc : ⟪c i, m⟫ = (1 / 2) * ⟪c i, v⟫ + (1 / 2) * ⟪c i, w⟫ := by
        rw [hm, inner_add_right, inner_smul_right, inner_smul_right]
      rw [hcalc]
      rcases lt_or_eq_of_le h1 with h1' | h1'
      · linarith
      · rcases lt_or_eq_of_le h2 with h2' | h2'
        · linarith
        · exact (hne i h1' h2').elim
    obtain ⟨ε, hεpos, hball⟩ := finite_slack_radius c e m hmstrict
    -- perpendicular nonzero direction
    have hne0 : w - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvw)
    have hker1 : Module.finrank ℝ
        (LinearMap.ker (innerSL ℝ (w - v) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) = 1 := by
      set G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
        (innerSL ℝ (w - v) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) with hG
      have hGapply : ∀ x : EuclideanSpace ℝ (Fin 2), G x = ⟪w - v, x⟫ := by
        intro x
        rw [hG]
        exact innerSL_apply_apply ℝ (w - v) x
      have hsurj : Function.Surjective G := by
        intro t
        refine ⟨(t / ‖w - v‖ ^ 2) • (w - v), ?_⟩
        rw [hGapply, inner_smul_right, real_inner_self_eq_norm_sq]
        have hnv : ‖w - v‖ ≠ 0 := norm_ne_zero_iff.mpr hne0
        have hsq : ‖w - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnv
        field_simp
      have hrank := LinearMap.finrank_range_add_finrank_ker G
      have hrange : LinearMap.range G = ⊤ := LinearMap.range_eq_top.mpr hsurj
      rw [hrange, finrank_top] at hrank
      have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      have hR : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
      rw [hE, hR] at hrank
      omega
    obtain ⟨u, hu_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hker1]; norm_num)
    have hu_inner : ⟪(u : EuclideanSpace ℝ (Fin 2)), w - v⟫ = 0 := by
      have hmem : (innerSL ℝ (w - v)) (u : EuclideanSpace ℝ (Fin 2)) = 0 := by
        simpa [LinearMap.mem_ker] using u.2
      rw [innerSL_apply_apply] at hmem
      rw [real_inner_comm]
      exact hmem
    have hu1_ne : (u : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      intro h
      apply hu_ne
      exact Subtype.ext h
    have hu1_pos : 0 < ‖(u : EuclideanSpace ℝ (Fin 2))‖ := norm_pos_iff.mpr hu1_ne
    set δ : EuclideanSpace ℝ (Fin 2) := (ε / (2 * ‖(u : EuclideanSpace ℝ (Fin 2))‖)) • (u : EuclideanSpace ℝ (Fin 2)) with hδ
    have hδne : δ ≠ 0 := by
      rw [hδ]
      refine smul_ne_zero ?_ hu1_ne
      positivity
    have hδinner : ⟪δ, w - v⟫ = 0 := by
      rw [hδ, inner_smul_left]
      rw [hu_inner]
      simp
    have hδnorm : ‖δ‖ < ε := by
      rw [hδ, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : ε / (2 * ‖(u : EuclideanSpace ℝ (Fin 2))‖) * ‖(u : EuclideanSpace ℝ (Fin 2))‖ = ε / 2 := by
        field_simp
      rw [this]
      linarith
    have hmx : m + δ ∈ Hirsch.Hpoly c e := by
      intro i
      have h := hball (m + δ) (by
        have hsub : m + δ - m = δ := by abel
        rw [hsub]
        exact hδnorm) i
      exact le_of_lt h
    have hmy : m - δ ∈ Hirsch.Hpoly c e := by
      intro i
      have h := hball (m - δ) (by
        have hsub : m - δ - m = -δ := by abel
        rw [hsub, norm_neg]
        exact hδnorm) i
      exact le_of_lt h
    have hmS : m ∈ segment ℝ v w := by
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hm]⟩
    have hopen : m ∈ openSegment ℝ (m + δ) (m - δ) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [smul_add, smul_sub]
      module
    have hxS : m + δ ∈ segment ℝ v w :=
      hext.left_mem_of_mem_openSegment hmx hmy hmS hopen
    obtain ⟨a, b, ha, hb, hab, hxab⟩ := hxS
    -- δ is a multiple of v - w, but also orthogonal to w - v
    have hδcalc : δ = (a - 1 / 2) • (v - w) := by
      have hbm : m + δ - m = δ := by abel
      rw [← hbm, ← hxab, hm]
      have hb' : b = 1 - a := by linarith
      rw [hb']
      module
    have hinner2 : ⟪v - w, w - v⟫ = -‖v - w‖ ^ 2 := by
      have : w - v = -(v - w) := by abel
      rw [this, inner_neg_right, real_inner_self_eq_norm_sq]
    have hzero : (a - 1 / 2) * ⟪v - w, w - v⟫ = 0 := by
      have h := hδinner
      rw [hδcalc, inner_smul_left] at h
      simpa using h
    rw [hinner2] at hzero
    have hnorm_ne : ‖v - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvw)
    have hnorm2 : ‖v - w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_ne
    have ha' : a = 1 / 2 := by
      rcases mul_eq_zero.mp hzero with h | h
      · linarith
      · exact absurd (neg_eq_zero.mp h) hnorm2
    have hδ0 : δ = 0 := by
      rw [hδcalc, ha']
      norm_num
    exact hδne hδ0
  · rintro ⟨i, hvi, hwi⟩
    have hvi' : v ∈ Set.extremePoints ℝ (faceOf c e {i}) := by
      have hmem : v ∈ faceOf c e {i} := by
        refine ⟨extremePoints_subset hv, ?_⟩
        intro j hj
        rw [Finset.mem_singleton] at hj
        subst hj
        exact hvi
      exact (inter_extremePoints_subset_extremePoints_of_subset
        (fun y hy => hy.1)) ⟨hmem, hv⟩
    have hwi' : w ∈ Set.extremePoints ℝ (faceOf c e {i}) := by
      have hmem : w ∈ faceOf c e {i} := by
        refine ⟨extremePoints_subset hw, ?_⟩
        intro j hj
        rw [Finset.mem_singleton] at hj
        subst hj
        exact hwi
      exact (inter_extremePoints_subset_extremePoints_of_subset
        (fun y hy => hy.1)) ⟨hmem, hw⟩
    exact adj_of_extremePoints_faceOf_row c e hf hb i hvi' hwi' hvw

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **Adjacency is sharing a tight row.**  For a bounded 2-dimensional facet
presentation, two vertices are adjacent iff some row is tight at both. -/
theorem solution {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : KleeWalkup67.FiveStep.IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e))
    {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e))
    (hw : w ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e)) (hvw : v ≠ w) :
    Hirsch.Adj (Hirsch.Hpoly c e) v w ↔
      ∃ i, i ∈ KleeWalkup67.FiveStep.TightSet c e v ∧
        i ∈ KleeWalkup67.FiveStep.TightSet c e w :=
  adj_iff_common_tight_aux c e hf hb hv hw hvw