-- Prove2me | solution 1 for ProjSchedTW.StableSchedules.pseudostable_iff_local_extreme
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:40:26.397071+00:00
-- url     : https://prove2.me/submissions/9001ceb7-328d-4062-a3bb-8a39e9c4e18c

import Mathlib
import Definitions.hex_1a.hex_9b.Def_ProjSchedTW_StableSchedules_Project
import Definitions.hex_e6.hex_6d.Def_ProjSchedTW_StableSchedules_Shifts
set_option autoImplicit false
namespace ProjSchedTW.StableSchedules

lemma res_of_order {n : ℕ} {K : Type} (P : Project n K) (T X : Fin (n + 2) → ℝ)
    (hT : T ∈ feasibleSet P) (hX : X ∈ timeFeasibleSet P)
    (h : scheduleOrder P T ⊆ scheduleOrder P X) : X ∈ feasibleSet P := by
  refine ⟨hX, hX.1, hX.2.1, ?_⟩
  intro k t ht
  unfold usage
  by_cases hA : (activeSet P X t).Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (activeSet P X t) T hA
    have sub : activeSet P X t ⊆ activeSet P T (T m) := by
      intro i hi
      have hi' := hi
      have hm' := hm
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hm' ⊢
      refine ⟨hmax i hi, ?_⟩
      by_cases him : i = m
      · subst him
        have : (0:ℝ) < P.p i := by linarith [hi'.1, hi'.2]
        linarith
      · by_contra hc
        push Not at hc
        have : (i, m) ∈ scheduleOrder P T := ⟨him, hc⟩
        have h2 := (h this).2
        simp only at h2
        linarith [hi'.2, hm'.1]
    calc ∑ i ∈ activeSet P X t, P.r i k ≤ ∑ i ∈ activeSet P T (T m), P.r i k :=
          Finset.sum_le_sum_of_subset sub
      _ ≤ P.R k := hT.2.2.2 k (T m) (hT.2.2.1 m)
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA]; simp

lemma seg_sub {n : ℕ} {K : Type} (P : Project n K) (T U : Fin (n + 2) → ℝ)
    (hT : T ∈ feasibleSet P) (hU : U ∈ feasibleSet P)
    (h : scheduleOrder P T ⊆ scheduleOrder P U ∨ scheduleOrder P U ⊆ scheduleOrder P T) :
    segment ℝ T U ⊆ feasibleSet P := by
  rintro X ⟨a, b, ha, hb, hab, rfl⟩
  have hp : ∀ q : ℝ, q = a * q + b * q := fun q => by rw [← add_mul, hab, one_mul]
  have htf : (a • T + b • U) ∈ timeFeasibleSet P := by
    refine ⟨?_, ?_, ?_⟩
    · simp [hT.1.1, hU.1.1]
    · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hT.1.2.1 i)) (mul_nonneg hb (hU.1.2.1 i))
    · intro e he
      have h1 := hT.1.2.2 e he
      have h2 := hU.1.2.2 e he
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg hb (sub_nonneg.2 h2),
        hp (P.δ e.1 e.2 : ℝ)]
  rcases h with h | h
  · apply res_of_order P T _ hT htf
    intro e he
    have he2 := h he
    refine ⟨he.1, ?_⟩
    have h1 := he.2
    have h2 := he2.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg hb (sub_nonneg.2 h2),
      hp (P.p e.1 : ℝ)]
  · apply res_of_order P U _ hU htf
    intro e he
    have he2 := h he
    refine ⟨he.1, ?_⟩
    have h1 := he2.2
    have h2 := he.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg hb (sub_nonneg.2 h2),
      hp (P.p e.1 : ℝ)]

theorem main {n : ℕ} {K : Type} (P : Project n K)
    (S : Fin (n + 2) → ℝ) :
    IsPseudostable P S ↔ IsLocalExtremePoint (feasibleSet P) S := by
  constructor
  · rintro ⟨hS, hno⟩
    refine ⟨hS, ?_⟩
    intro x1 x2 hseg hmem
    obtain ⟨a, b, ha, hb, hab, hSe⟩ := hmem
    have hco : ∀ i, a * x1 i + b * x2 i = S i := fun i => by
      have := congrFun hSe i
      simpa using this
    have hb' : a = 1 - b := by linarith
    by_cases h1 : x1 = S
    · subst h1
      refine ⟨rfl, ?_⟩
      funext i
      have h := hco i
      have : b * (x2 i - x1 i) = 0 := by rw [hb'] at h; linear_combination h
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hb.ne'
      · linarith
    exfalso
    have hx2 : ∀ i, x2 i = S i + (-a / b) * (x1 i - S i) := by
      intro i
      have h := hco i
      field_simp
      rw [hb'] at h ⊢
      linear_combination h
    set lam : ℝ := -a / b with hlam
    have hlamneg : lam < 0 := by
      rw [hlam]; exact div_neg_of_neg_of_pos (by linarith) hb
    set d : Fin (n + 2) → ℝ := x1 - S with hd
    have hdne : d ≠ 0 := fun h => h1 (by
      funext i; have := congrFun h i; simp [hd] at this; linarith)
    -- eventual order inclusion
    have hev : ∀ᶠ s in nhds (0:ℝ), ∀ e : Fin (n + 2) × Fin (n + 2),
        S e.2 < S e.1 + (P.p e.1 : ℝ) →
        (S + s • d) e.2 < (S + s • d) e.1 + (P.p e.1 : ℝ) := by
      rw [Filter.eventually_all]
      intro e
      by_cases h : S e.2 < S e.1 + (P.p e.1 : ℝ)
      · have hc : Continuous fun s : ℝ =>
            (S e.1 + (P.p e.1 : ℝ) - S e.2) + s * (d e.1 - d e.2) := by fun_prop
        have h0 : (0:ℝ) < (S e.1 + (P.p e.1 : ℝ) - S e.2) + 0 * (d e.1 - d e.2) := by
          linarith
        filter_upwards [(hc.tendsto 0).eventually (lt_mem_nhds h0)] with s hs
        intro _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [zero_mul, add_zero] at *
        linarith
      · exact Filter.Eventually.of_forall (fun s hh => absurd hh h)
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
    set ε : ℝ := min (min (δ / 2) 1) (-lam) with hε
    have hε0 : 0 < ε := lt_min (lt_min (by linarith) one_pos) (by linarith)
    have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hε2 : ε ≤ -lam := min_le_right _ _
    have hε3 : ε < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
    have hSseg : S ∈ segment ℝ x1 x2 := openSegment_subset_segment ℝ x1 x2 ⟨a, b, ha, hb, hab, hSe⟩
    have hS'seg : S + ε • d ∈ segment ℝ x1 x2 := by
      apply (convex_segment x1 x2).segment_subset hSseg (left_mem_segment ℝ x1 x2)
      refine ⟨1 - ε, ε, by linarith, hε0.le, by ring, ?_⟩
      funext i; simp [hd]; ring
    have hS''seg : S + (-ε) • d ∈ segment ℝ x1 x2 := by
      apply (convex_segment x1 x2).segment_subset hSseg (right_mem_segment ℝ x1 x2)
      have ht : 0 ≤ ε / (-lam) := div_nonneg hε0.le (by linarith)
      have ht1 : ε / (-lam) ≤ 1 := (div_le_one (by linarith)).2 hε2
      refine ⟨1 - ε / (-lam), ε / (-lam), by linarith, ht, by ring, ?_⟩
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd, Pi.sub_apply]
      rw [hx2 i]
      have hh : ε / (-lam) * lam = -ε := by
        have : lam ≠ 0 := hlamneg.ne
        field_simp
      linear_combination (x1 i - S i) * hh
    have hM1 := hseg hS'seg
    have hM2 := hseg hS''seg
    have hne1 : S + ε • d ≠ S := fun h => hdne (by
      have : ε • d = 0 := by simpa using h
      rcases smul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hε0.ne'
      · exact h0)
    have hne2 : S + (-ε) • d ≠ S := fun h => hdne (by
      have : (-ε) • d = 0 := by simpa using h
      rcases smul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (by linarith)
      · exact h0)
    refine hno ⟨S + ε • d, S + (-ε) • d, ?_, ?_, ?_⟩
    · refine ⟨⟨hS, hM1, hne1⟩, Or.inr ?_⟩
      intro e he
      refine ⟨he.1, ?_⟩
      by_contra hc
      push Not at hc
      have := hδs (y := ε) (by simpa [abs_of_pos hε0] using hε3) e hc
      linarith [he.2]
    · refine ⟨⟨hS, hM2, hne2⟩, Or.inr ?_⟩
      intro e he
      refine ⟨he.1, ?_⟩
      by_contra hc
      push Not at hc
      have := hδs (y := -ε) (by simpa [abs_of_pos hε0] using hε3) e hc
      linarith [he.2]
    · refine ⟨hne1, hne2, -1, by norm_num, ?_⟩
      funext i; simp
  · rintro ⟨hS, hext⟩
    refine ⟨hS, ?_⟩
    rintro ⟨S', S'', ⟨⟨_, hS'M, hne'⟩, hm'⟩, ⟨⟨_, hS''M, hne''⟩, hm''⟩, _, _, lam, hlam, hrel⟩
    have hseg1 := seg_sub P S S' hS hS'M hm'
    have hseg2 := seg_sub P S S'' hS hS''M hm''
    have hrel' : ∀ i, S'' i = S i + lam * (S' i - S i) := fun i => by
      have := congrFun hrel i; simp at this; linarith
    have hone : (0:ℝ) < 1 - lam := by linarith
    have hmem : S ∈ openSegment ℝ S' S'' := by
      refine ⟨-lam / (1 - lam), 1 / (1 - lam), div_pos (by linarith) hone,
        div_pos one_pos hone, by field_simp; ring, ?_⟩
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrel' i]
      field_simp
      ring
    have hsub : segment ℝ S' S'' ⊆ feasibleSet P := by
      rintro X ⟨a, b, ha, hb, hab, rfl⟩
      -- X = S + s d with s = a + b lam
      set s : ℝ := a + b * lam with hs
      have hXe : (a • S' + b • S'') = S + s • (S' - S) := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [hrel' i, hs]
        have : b = 1 - a := by linarith
        subst this
        ring
      rw [hXe]
      by_cases hs0 : 0 ≤ s
      · apply hseg1
        have hs1 : s ≤ 1 := by nlinarith
        refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
        funext i; simp; ring
      · apply hseg2
        push Not at hs0
        have hsl : s / lam ≤ 1 := by
          rw [div_le_one_of_neg hlam]; nlinarith
        have ht0 : 0 ≤ s / lam := div_nonneg_of_nonpos hs0.le hlam.le
        refine ⟨1 - s / lam, s / lam, by linarith, ht0, by ring, ?_⟩
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [hrel' i]
        have hh : s / lam * lam = s := div_mul_cancel₀ s hlam.ne
        linear_combination (S' i - S i) * hh
    have := (hext S' S'' hsub hmem).1
    exact hne' this

end ProjSchedTW.StableSchedules

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.StableSchedules.Project n K)
    (S : Fin (n + 2) → ℝ) :
    ProjSchedTW.StableSchedules.IsPseudostable P S ↔ ProjSchedTW.StableSchedules.IsLocalExtremePoint (ProjSchedTW.StableSchedules.feasibleSet P) S :=
  ProjSchedTW.StableSchedules.main P S
