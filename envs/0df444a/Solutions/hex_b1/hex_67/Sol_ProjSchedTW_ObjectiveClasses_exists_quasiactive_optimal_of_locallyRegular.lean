-- Prove2me | solution 1 for ProjSchedTW.ObjectiveClasses.exists_quasiactive_optimal_of_locallyRegular
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:03:55.611901+00:00
-- url     : https://prove2.me/submissions/56684616-f818-4b53-ae39-e00ad46d0ddf

import Mathlib
import Definitions.hex_c7.hex_c8.Def_ProjSchedTW_ObjectiveClasses_Project
import Definitions.hex_34.hex_f6.Def_ProjSchedTW_ObjectiveClasses_Classes
set_option autoImplicit false
namespace ProjSchedTW.ObjectiveClasses

lemma walk_bound {n : ℕ} {K : Type} (P : Project n K) {S : Fin (n + 2) → ℝ}
    (hS : S ∈ timeFeasibleSet P) {i j : Fin (n + 2)} {w : ℤ}
    (h : NetworkWalk P.E P.δ i j w) : (w : ℝ) ≤ S j - S i := by
  induction h with
  | refl => simp
  | step hw hm ih =>
    rename_i j l w
    have := hS.2.2 (j, l) hm
    push_cast
    simp only at this
    linarith

lemma poly_bdd {n : ℕ} {K : Type} (P : Project n K) {S : Fin (n + 2) → ℝ}
    (hT : S ∈ timeFeasibleSet P) (i : Fin (n + 2)) :
    S i ≤ (P.dbar : ℝ) := by
  obtain ⟨w, hw, hwalk⟩ := P.path_to_last i
  have h1 := walk_bound P hT hwalk
  have h2 := hT.2.2 _ P.back_arc
  simp only [P.back_weight, hT.1] at h2
  have h3 : ((P.p i : ℤ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have h4 : (0 : ℝ) ≤ (P.p i : ℝ) := Nat.cast_nonneg _
  push_cast at h2 h3
  linarith

lemma poly_closed {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2))) :
    IsClosed (orderPolytope P O) := by
  have : orderPolytope P O = {S | S 0 = 0} ∩ (⋂ i, {S | 0 ≤ S i}) ∩
      (⋂ e ∈ P.E, {S : Fin (n + 2) → ℝ | (P.δ e.1 e.2 : ℝ) ≤ S e.2 - S e.1}) ∩
      (⋂ e ∈ O, {S : Fin (n + 2) → ℝ | S e.1 + (P.p e.1 : ℝ) ≤ S e.2}) := by
    ext S
    simp only [orderPolytope, timeFeasibleSet, Set.mem_setOf_eq, Set.mem_inter_iff,
      Set.mem_iInter]
    tauto
  rw [this]
  refine (((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_biInter fun e _ => isClosed_le continuous_const
      ((continuous_apply _).sub (continuous_apply _)))).inter
    (isClosed_biInter fun e _ => isClosed_le
      ((continuous_apply _).add continuous_const) (continuous_apply _))

lemma poly_inf {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2)))
    {S S' : Fin (n + 2) → ℝ} (h : S ∈ orderPolytope P O) (h' : S' ∈ orderPolytope P O) :
    S ⊓ S' ∈ orderPolytope P O := by
  obtain ⟨⟨a0, a1, a2⟩, a3⟩ := h
  obtain ⟨⟨b0, b1, b2⟩, b3⟩ := h'
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [a0, b0]
  · intro i; simp [a1 i, b1 i]
  · intro e he
    have c1 := a2 e he
    have c2 := b2 e he
    simp only [Pi.inf_apply]
    rcases le_total (S e.1) (S' e.1) with h | h <;> rcases le_total (S e.2) (S' e.2) with h' | h'
    · rw [min_eq_left h, min_eq_left h']; exact c1
    · rw [min_eq_left h, min_eq_right h']; linarith
    · rw [min_eq_right h, min_eq_left h']; linarith
    · rw [min_eq_right h, min_eq_right h']; exact c2
  · intro e he
    have c1 := a3 e he
    have c2 := b3 e he
    simp only [Pi.inf_apply]
    rcases le_total (S e.1) (S' e.1) with h | h
    · rw [min_eq_left h]; exact le_min c1 (by linarith)
    · rw [min_eq_right h]; exact le_min (by linarith) c2

lemma poly_least_unused_marker {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2)))
    (hne : (orderPolytope P O).Nonempty) : ∃ L, IsLeast (orderPolytope P O) L := by
  have hcomp : IsCompact (orderPolytope P O) := by
    refine Metric.isCompact_of_isClosed_isBounded (poly_closed P O) ?_
    refine (Metric.isBounded_Icc (0 : Fin (n + 2) → ℝ) (fun _ => (P.dbar : ℝ))).subset ?_
    intro S hS
    exact ⟨fun i => hS.1.2.1 i, fun i => poly_bdd P hS.1 i⟩
  obtain ⟨M, hM, hMmin⟩ := hcomp.exists_isMinOn hne
    (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)).continuousOn
  refine ⟨M, hM, fun S hS => ?_⟩
  have h1 := hMmin (poly_inf P O hM hS)
  have h3 : ∑ i, (M ⊓ S) i ≤ ∑ i, M i := Finset.sum_le_sum fun i _ => by simp
  have h4 : ∑ i, M i ≤ ∑ i, (M ⊓ S) i := by simpa using h1
  intro i
  by_contra hlt
  push Not at hlt
  have : ∑ i, (M ⊓ S) i < ∑ i, M i :=
    Finset.sum_lt_sum (fun j _ => by simp) ⟨i, Finset.mem_univ _, by simp [hlt.le, hlt]⟩
  linarith

lemma poly_feasible {n : ℕ} {K : Type} (P : Project n K) {S : Fin (n + 2) → ℝ}
    (hS : S ∈ feasibleSet P) : orderPolytope P (scheduleOrder P S) ⊆ feasibleSet P := by
  intro S' hS'
  refine ⟨hS'.1, hS'.1.1, hS'.1.2.1, fun k t ht => ?_⟩
  classical
  by_cases hA : (activeSet P S' t).Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (activeSet P S' t) S hA
    have hsub : activeSet P S' t ⊆ activeSet P S (S m) := by
      intro i hi
      have hi' := hi
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hm ⊢
      refine ⟨hmax i hi, ?_⟩
      by_cases him : i = m
      · subst him; exact lt_add_of_pos_right _ (by
          have := lt_of_le_of_lt hi'.1 hi'.2
          have hp : (0 : ℝ) < P.p i := by linarith
          exact hp)
      · by_contra hnot
        push Not at hnot
        have hord : (i, m) ∈ scheduleOrder P S := by
          refine ⟨him, ?_⟩
          simpa using hnot
        have := hS'.2 _ hord
        simp only at this
        linarith [hm.1, hm.2, hi'.1, hi'.2]
    have h0 : 0 ≤ S m := hS.1.2.1 m
    calc usage P S' k t = ∑ i ∈ activeSet P S' t, P.r i k := rfl
      _ ≤ ∑ i ∈ activeSet P S (S m), P.r i k :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ P.R k := hS.2.2.2 k _ h0
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    simp [usage, hA]


lemma poly_compact {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2))) :
    IsCompact (orderPolytope P O) := by
  refine Metric.isCompact_of_isClosed_isBounded (poly_closed P O) ?_
  refine (Metric.isBounded_Icc (0 : Fin (n + 2) → ℝ) (fun _ => (P.dbar : ℝ))).subset ?_
  intro S hS
  exact ⟨fun i => hS.1.2.1 i, fun i => poly_bdd P hS.1 i⟩

lemma poly_convex {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2)))
    {S S' : Fin (n + 2) → ℝ} (h : S ∈ orderPolytope P O) (h' : S' ∈ orderPolytope P O)
    {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    l • S' + (1 - l) • S ∈ orderPolytope P O := by
  obtain ⟨⟨a0, a1, a2⟩, a3⟩ := h
  obtain ⟨⟨b0, b1, b2⟩, b3⟩ := h'
  have h1' : 0 ≤ 1 - l := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [a0, b0]
  · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg h0 (b1 i)) (mul_nonneg h1' (a1 i))
  · intro e he
    have c1 := a2 e he
    have c2 := b2 e he
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 c2), mul_nonneg h1' (sub_nonneg.2 c1)]
  · intro e he
    have c1 := a3 e he
    have c2 := b3 e he
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 c2), mul_nonneg h1' (sub_nonneg.2 c1)]

lemma feasible_compact {n : ℕ} {K : Type} (P : Project n K) : IsCompact (feasibleSet P) := by
  have hQ : (scheduleOrder P '' feasibleSet P).Finite := Set.toFinite _
  have : feasibleSet P = ⋃ O ∈ scheduleOrder P '' feasibleSet P, orderPolytope P O := by
    ext S
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · intro hS
      exact ⟨scheduleOrder P S, ⟨S, hS, rfl⟩, ⟨hS.1, fun e he => he.2⟩⟩
    · rintro ⟨O, ⟨S₀, hS₀, rfl⟩, hS⟩
      exact poly_feasible P hS₀ hS
  rw [this]
  exact hQ.isCompact_biUnion fun O _ => poly_compact P O

theorem main {n : ℕ} {K : Type} (P : Project n K)
    (f : (Fin (n + 2) → ℝ) → ℝ) (hf : IsLocallyRegular P f) (hS : (feasibleSet P).Nonempty) :
    ∃ S : Fin (n + 2) → ℝ, IsQuasiactive P S ∧ IsOptimal P f S := by
  classical
  have hcomp := feasible_compact P
  have hlsc : LowerSemicontinuousOn f (feasibleSet P) :=
    hf.1.mono (fun S hS => hS.1.2.1)
  obtain ⟨m, hm, hmin⟩ := hlsc.exists_isMinOn hS hcomp
  have hOpt : IsCompact (feasibleSet P ∩ f ⁻¹' Set.Iic (f m)) := hlsc.isCompact_inter_preimage_Iic hcomp (f m)
  obtain ⟨S, hSO, hSmin⟩ := hOpt.exists_isMinOn ⟨m, hm, (le_refl (f m) : f m ≤ f m)⟩
    (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)).continuousOn
  have hSf : S ∈ feasibleSet P := hSO.1
  have hSm : f S ≤ f m := hSO.2
  refine ⟨S, ⟨hSf, ?_⟩, hSf, fun S' hS' => hSm.trans (hmin hS')⟩
  rintro ⟨S', ⟨⟨_, hS'f, hne⟩, hsub⟩, hle, _⟩
  have hSp : S ∈ orderPolytope P (scheduleOrder P S) := ⟨hSf.1, fun e he => he.2⟩
  have hS'p : S' ∈ orderPolytope P (scheduleOrder P S) :=
    ⟨hS'f.1, fun e he => (hsub he).2⟩
  have hev : ∀ᶠ l in nhdsWithin (0 : ℝ) (Set.Ioi 0), l ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ e : Fin (n + 2) × Fin (n + 2), e ∉ scheduleOrder P S → e.1 ≠ e.2 →
        ¬ ((l • S' + (1 - l) • S) e.1 + (P.p e.1 : ℝ) ≤ (l • S' + (1 - l) • S) e.2) := by
    refine Filter.Eventually.and (show ∀ᶠ l in nhdsWithin (0 : ℝ) (Set.Ioi 0), l ∈ Set.Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one) ?_
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    rw [Filter.eventually_all]
    intro e
    by_cases hc : e ∉ scheduleOrder P S ∧ e.1 ≠ e.2
    · have h0 : S e.2 < S e.1 + (P.p e.1 : ℝ) := by
        by_contra hh
        exact hc.1 ⟨hc.2, not_lt.1 hh⟩
      have hcont : Continuous (fun l : ℝ => (l • S' + (1 - l) • S) e.2 -
          (l • S' + (1 - l) • S) e.1 - (P.p e.1 : ℝ)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
      have := (hcont.tendsto 0).eventually (gt_mem_nhds
        (show (fun l : ℝ => (l • S' + (1 - l) • S) e.2 -
          (l • S' + (1 - l) • S) e.1 - (P.p e.1 : ℝ)) 0 < 0 by simp; linarith))
      filter_upwards [this] with l hl
      intro _ _ hh
      linarith
    · exact Filter.Eventually.of_forall fun l h1 h2 => absurd ⟨h1, h2⟩ hc
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hev.exists
  set Sl := l • S' + (1 - l) • S with hSl
  have hSlp : Sl ∈ orderPolytope P (scheduleOrder P S) := poly_convex P _ hSp hS'p hl0.le hl1.le
  have hSlf : Sl ∈ feasibleSet P := poly_feasible P hSf hSlp
  have hOeq : scheduleOrder P Sl = scheduleOrder P S := by
    ext e
    constructor
    · intro he
      by_contra hn
      exact hl e hn he.1 he.2
    · intro he
      exact ⟨he.1, hSlp.2 e he⟩
  have hSle : Sl ≤ S := by
    intro i
    have := hle i
    simp only [hSl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hreg := hf.2 S hSf Sl ⟨hSlp, hOeq⟩ S ⟨hSp, rfl⟩ hSle
  have hSlO : Sl ∈ feasibleSet P ∩ f ⁻¹' Set.Iic (f m) := ⟨hSlf, hreg.trans hSm⟩
  have hmin2 := hSmin hSlO
  have hlt : ∑ i, Sl i < ∑ i, S i := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hjlt : S' j < S j := lt_of_le_of_ne (hle j) hj
    refine Finset.sum_lt_sum (fun i _ => hSle i) ⟨j, Finset.mem_univ _, ?_⟩
    simp only [hSl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have : ∑ i, S i ≤ ∑ i, Sl i := hmin2
  linarith

end ProjSchedTW.ObjectiveClasses

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.ObjectiveClasses.Project n K)
    (f : (Fin (n + 2) → ℝ) → ℝ) (hf : ProjSchedTW.ObjectiveClasses.IsLocallyRegular P f)
    (hS : (ProjSchedTW.ObjectiveClasses.feasibleSet P).Nonempty) :
    ∃ S : Fin (n + 2) → ℝ, ProjSchedTW.ObjectiveClasses.IsQuasiactive P S ∧
      ProjSchedTW.ObjectiveClasses.IsOptimal P f S :=
  ProjSchedTW.ObjectiveClasses.main P f hf hS
