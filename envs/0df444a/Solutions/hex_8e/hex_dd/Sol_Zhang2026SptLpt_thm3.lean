-- Prove2me | solution 1 for Zhang2026SptLpt.thm3
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T16:48:51.822704+00:00
-- url     : https://prove2.me/submissions/025f9743-a215-4b28-ad7c-c1cd6c99ef61

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

open Finset Zhang2026SptLpt

namespace ZSL26T3

/-! ### General helpers -/

theorem before_le {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (h : ℕ) (σ : Fin n → Fin m)
    (i : Fin m) (j : Fin n) :
    before p h σ i j ≤ ∑ k ∈ univ.filter (fun k => σ k = i ∧ k ≠ j), p k := by
  unfold before
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hp k)
  intro k; simp only [mem_filter, mem_univ, true_and]; tauto

theorem sum_machines_filter_ne {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (t : Fin n) :
    ∑ i, ∑ k ∈ univ.filter (fun k => σ k = i ∧ k ≠ t), p k = ∑ k, p k - p t := by
  simp_rw [sum_filter]
  rw [sum_comm]
  have : ∀ k : Fin n, (∑ i : Fin m, if σ k = i ∧ k ≠ t then p k else 0) =
      if k ≠ t then p k else 0 := by
    intro k
    by_cases hk : k = t
    · simp [hk]
    · simp [hk]
  simp_rw [this]
  rw [← sum_filter, filter_ne', sum_erase_eq_sub (mem_univ t)]

theorem sum_machines_filter {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) :
    ∑ i, ∑ k ∈ univ.filter (fun k => σ k = i), p k = ∑ k, p k := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

theorem load_le_sched {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (s : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) (i : Fin m) (hn : 0 < n) :
    ∑ k ∈ univ.filter (fun k => x.1 k = i), p k ≤ s i * ⨆ j, schedCompl p s x j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbdd : BddAbove (Set.range (fun j => schedCompl p s x j)) :=
    Set.finite_range _ |>.bddAbove
  have hsc_nonneg : ∀ j, 0 ≤ schedCompl p s x j := fun j =>
    div_nonneg (sum_nonneg (fun k _ => hp k)) (hs _).le
  rcases (univ.filter (fun k => x.1 k = i)).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, sum_empty]
    exact mul_nonneg (hs i).le ((hsc_nonneg ⟨0, hn⟩).trans (le_ciSup hbdd _))
  · obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun k => x.2 k) hne
    simp only [mem_filter, mem_univ, true_and] at hj
    have hfil : univ.filter (fun k => x.1 k = x.1 j ∧ x.2 k ≤ x.2 j) =
        univ.filter (fun k => x.1 k = i) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, hj]
      constructor
      · exact fun h => h.1
      · intro hk
        exact ⟨hk, hmax k (by simpa using hk)⟩
    have hle : schedCompl p s x j ≤ ⨆ j, schedCompl p s x j := le_ciSup hbdd j
    have hval : schedCompl p s x j = (∑ k ∈ univ.filter (fun k => x.1 k = i), p k) / s i := by
      unfold schedCompl; rw [hfil, hj]
    rw [hval, div_le_iff₀ (hs i)] at hle
    linarith [mul_comm (s i) (⨆ j, schedCompl p s x j)]


lemma gfun_nonneg {m : ℕ} (s : Fin m → ℝ) (i : Fin m) (R p : ℝ) (hp : 0 ≤ p) :
    0 ≤ gfun s i R p := by
  unfold gfun; split_ifs
  · exact le_rfl
  · exact le_max_of_le_left hp

lemma posPart_scale (x M : ℝ) (hM : 0 < M) : Zhang2026SptLpt.posPart (x / M) = Zhang2026SptLpt.posPart x / M := by
  unfold Zhang2026SptLpt.posPart; rw [← max_div_div_right hM.le, zero_div]

lemma gfun_scale {m : ℕ} (s : Fin m → ℝ) (i : Fin m) (R p M : ℝ) (hM : 0 < M) :
    gfun s i (R / M) (p / M) = gfun s i R p / M := by
  unfold gfun
  have e : s i * (R / M) = s i * R / M := by ring
  rw [e]
  by_cases hc : s i * R ≤ p
  · rw [if_pos ((div_le_div_iff_of_pos_right hM).2 hc), if_pos hc, zero_div]
  · rw [if_neg (fun h' => hc ((div_le_div_iff_of_pos_right hM).1 h')), if_neg hc,
      ← max_div_div_right hM.le, sub_div]

theorem main (m h : ℕ) (s : Fin m → ℝ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i)
    (hmono : StrictMono s) : UpperCmax s h (UT s h (by omega)) := by
  have hm : 0 < m := by omega
  set H := (univ : Finset (Fin m)).filter (fun i : Fin m => (i : ℕ) < h) with hHdef
  set L := (univ : Finset (Fin m)).filter (fun i : Fin m => h ≤ (i : ℕ)) with hLdef
  have hHL : ∀ f : Fin m → ℝ, ∑ i ∈ H, f i + ∑ i ∈ L, f i = ∑ i, f i := by
    intro f
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin m => (i : ℕ) < h) f]
    congr 1
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i; simp [hLdef, not_lt]
  have key : ∀ R p : ℝ, p + ∑ i ∈ H, Zhang2026SptLpt.posPart (s i * R - p) + ∑ i ∈ L, gfun s i R p ≤ ∑ i, s i →
      p + ∑ i ∈ L, gfun s i R p ≤ capE s p →
      0 ≤ p → p ≤ s ⟨m - 1, by omega⟩ → 1 ≤ R → R ≤ UT s h (by omega) := by
    intro R p h1 h2 h3 h4 h5
    unfold UT
    apply le_csSup
    · refine ⟨(∑ i, s i) / s ⟨0, hm⟩, ?_⟩
      rintro R' ⟨p', h1', -, hp0', -, -⟩
      rw [le_div_iff₀ (hs _)]
      have h0mem : (⟨0, hm⟩ : Fin m) ∈ (univ : Finset (Fin m)).filter
          (fun i : Fin m => (i : ℕ) < h) := by simp; omega
      have hpos : s ⟨0, hm⟩ * R' - p' ≤ ∑ i ∈ (univ : Finset (Fin m)).filter
          (fun i : Fin m => (i : ℕ) < h), Zhang2026SptLpt.posPart (s i * R' - p') :=
        (le_max_left _ _).trans (single_le_sum (f := fun i => Zhang2026SptLpt.posPart (s i * R' - p'))
          (fun i _ => le_max_right _ _) h0mem)
      have hg : 0 ≤ ∑ i ∈ (univ : Finset (Fin m)).filter (fun i : Fin m => h ≤ (i : ℕ)),
          gfun s i R' p' := sum_nonneg fun i _ => gfun_nonneg s i R' p' hp0'
      linarith
    · exact ⟨p, h1, h2, h3, h4, h5⟩
  have hUT1 : 1 ≤ UT s h (by omega) := by
    have e1 : ∀ i, Zhang2026SptLpt.posPart (s i * 1 - 0) = s i := fun i => by
      unfold Zhang2026SptLpt.posPart; rw [mul_one, sub_zero]; exact max_eq_left (hs i).le
    have e2 : ∀ i, gfun s i 1 0 = s i := fun i => by
      unfold gfun; rw [mul_one, if_neg (not_le.2 (hs i)), sub_zero]; exact max_eq_right (hs i).le
    refine key 1 0 ?_ ?_ le_rfl (hs _).le le_rfl
    · simp only [e1, e2, zero_add]; rw [hHL]
    · simp only [e2, zero_add]
      unfold capE
      rw [show (univ : Finset (Fin m)).filter (fun i => (0 : ℝ) ≤ s i) = univ by
        ext i; simp [(hs i).le]]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hs i).le)
  intro n q hq σ hσ
  have hq0 : ∀ j, 0 ≤ q j := fun j => (hq j).le
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    unfold makespan optMakespan
    simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun j => compl q s h σ j)
  obtain ⟨x, hx⟩ := exists_eq_ciInf_of_finite
    (f := fun x : (Fin n → Fin m) × Equiv.Perm (Fin n) => ⨆ j, schedCompl q s x j)
  unfold makespan optMakespan
  rw [← ht, ← hx]
  set R0 := compl q s h σ t with hR0
  set M := ⨆ j, schedCompl q s x j with hMdef
  have hL : ∀ i, ∑ k ∈ univ.filter (fun k => x.1 k = i), q k ≤ s i * M :=
    fun i => load_le_sched q hq0 s hs x i hn
  have hjob : ∀ k, q k ≤ s (x.1 k) * M := fun k =>
    (single_le_sum (f := q) (fun _ _ => hq0 _) (by simp : k ∈ univ.filter
      (fun k' => x.1 k' = x.1 k))).trans (hL (x.1 k))
  have hM : 0 < M := by
    have := hjob t
    have := hq t
    by_contra hc; push Not at hc
    nlinarith [hs (x.1 t)]
  have hP : ∑ k, q k ≤ (∑ i, s i) * M := by
    rw [← sum_machines_filter q x.1, sum_mul]
    exact sum_le_sum fun i _ => hL i
  have hNEi : ∀ i, s i * R0 ≤ q t + before q h σ i t := by
    intro i
    have := hσ t i
    rw [le_div_iff₀ (hs i)] at this
    linarith
  have hA0 : ∀ i, 0 ≤ before q h σ i t := fun i => sum_nonneg fun k _ => hq0 k
  have hApos : ∀ i, Zhang2026SptLpt.posPart (s i * R0 - q t) ≤ before q h σ i t := fun i =>
    max_le (by linarith [hNEi i]) (hA0 i)
  have hprecL : ∀ i k, ¬ ((i : Fin m) : ℕ) < h → prec q h i k t → q t ≤ q k := by
    intro i k hi hk
    unfold prec at hk
    rw [if_neg hi] at hk
    rcases hk with h' | ⟨h', _⟩
    · exact h'.le
    · exact h'.ge
  have hAL : ∀ i : Fin m, h ≤ (i : ℕ) → gfun s i R0 (q t) ≤ before q h σ i t := by
    intro i hi
    unfold gfun
    split_ifs with hc
    · exact hA0 i
    · push Not at hc
      refine max_le ?_ (by linarith [hNEi i])
      have hpos : 0 < before q h σ i t := by linarith [hNEi i]
      unfold before at hpos ⊢
      obtain ⟨k, hk⟩ : (univ.filter (fun k => σ k = i ∧ k ≠ t ∧ prec q h i k t)).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        rw [hemp, sum_empty] at hpos
        exact lt_irrefl _ hpos
      have hkp := (mem_filter.1 hk).2.2.2
      exact (hprecL i k (by omega) hkp).trans (single_le_sum (f := q) (fun _ _ => hq0 _) hk)
  have hsumA : q t + ∑ i, before q h σ i t ≤ ∑ k, q k := by
    have e := sum_machines_filter_ne q σ t
    have : ∑ i, before q h σ i t ≤ ∑ i, ∑ k ∈ univ.filter (fun k => σ k = i ∧ k ≠ t), q k :=
      sum_le_sum fun i _ => before_le q hq0 h σ i t
    linarith
  have key_a : q t + ∑ i ∈ H, Zhang2026SptLpt.posPart (s i * R0 - q t) + ∑ i ∈ L, gfun s i R0 (q t) ≤
      (∑ i, s i) * M := by
    have e1 : ∑ i ∈ H, Zhang2026SptLpt.posPart (s i * R0 - q t) ≤ ∑ i ∈ H, before q h σ i t :=
      sum_le_sum fun i _ => hApos i
    have e2 : ∑ i ∈ L, gfun s i R0 (q t) ≤ ∑ i ∈ L, before q h σ i t :=
      sum_le_sum fun i hi => hAL i (mem_filter.1 hi).2
    have e3 := hHL (fun i => before q h σ i t)
    linarith
  -- the jobs that must run on machines of speed at least `q t / M`
  set G := (univ : Finset (Fin n)).filter
    (fun k => h ≤ ((σ k : Fin m) : ℕ) ∧ k ≠ t ∧ prec q h (σ k) k t) with hGdef
  have hGL : ∑ i ∈ L, before q h σ i t = ∑ k ∈ G, q k := by
    rw [← sum_fiberwise_of_maps_to (g := σ) (t := L)
      (fun k hk => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2.1⟩)]
    refine sum_congr rfl fun i hi => ?_
    unfold before
    congr 1
    ext k
    simp only [hGdef, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hk1, hk2, hk3⟩
      subst hk1
      exact ⟨⟨(mem_filter.1 hi).2, hk2, hk3⟩, rfl⟩
    · rintro ⟨⟨_, hk2, hk3⟩, hk1⟩
      subst hk1
      exact ⟨rfl, hk2, hk3⟩
  have htG : t ∉ G := by simp [hGdef]
  set I := (univ : Finset (Fin m)).filter (fun i => q t / M ≤ s i) with hIdef
  have hsub : insert t G ⊆ (univ : Finset (Fin n)).filter (fun k => x.1 k ∈ I) := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and, hIdef]
    rw [div_le_iff₀ hM]
    rcases mem_insert.1 hk with rfl | hk
    · exact hjob k
    · have hk' := (mem_filter.1 hk).2
      exact (hprecL (σ k) k (by omega) hk'.2.2).trans (hjob k)
  have key_b : q t + ∑ i ∈ L, gfun s i R0 (q t) ≤ capE s (q t / M) * M := by
    have e2 : ∑ i ∈ L, gfun s i R0 (q t) ≤ ∑ i ∈ L, before q h σ i t :=
      sum_le_sum fun i hi => hAL i (mem_filter.1 hi).2
    have e4 : q t + ∑ k ∈ G, q k = ∑ k ∈ insert t G, q k := (sum_insert htG).symm
    have e5 : ∑ k ∈ insert t G, q k ≤ ∑ k ∈ (univ : Finset (Fin n)).filter (fun k => x.1 k ∈ I),
        q k := sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hq0 k)
    have e6 : ∑ k ∈ (univ : Finset (Fin n)).filter (fun k => x.1 k ∈ I), q k ≤ capE s (q t / M) * M := by
      rw [← sum_fiberwise_of_maps_to (g := x.1) (t := I) (fun k hk => (mem_filter.1 hk).2)]
      unfold capE
      rw [← hIdef, sum_mul]
      refine sum_le_sum fun i hi => ?_
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hq0 k)) (hL i)
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact hk.2
    linarith
  have hmax : q t ≤ s ⟨m - 1, by omega⟩ * M := by
    refine (hjob t).trans (mul_le_mul_of_nonneg_right (hmono.monotone ?_) hM.le)
    rw [Fin.le_iff_val_le_val]
    have := (x.1 t).isLt
    simp only
    omega
  by_cases hR : 1 ≤ R0 / M
  · have hmem := key (R0 / M) (q t / M) ?_ ?_ (div_nonneg (hq0 t) hM.le) ?_ hR
    · calc R0 = R0 / M * M := by field_simp
        _ ≤ UT s h _ * M := mul_le_mul_of_nonneg_right hmem hM.le
    · have e : ∀ i, Zhang2026SptLpt.posPart (s i * (R0 / M) - q t / M) = Zhang2026SptLpt.posPart (s i * R0 - q t) / M := by
        intro i; rw [← posPart_scale _ _ hM]; congr 1; ring
      simp only [e, gfun_scale s _ R0 (q t) M hM, ← sum_div]
      rw [← add_div, ← add_div, div_le_iff₀ hM]
      exact key_a
    · simp only [gfun_scale s _ R0 (q t) M hM, ← sum_div]
      rw [← add_div, div_le_iff₀ hM]
      exact key_b
    · rw [div_le_iff₀ hM]; exact hmax
  · push Not at hR
    rw [div_lt_one hM] at hR
    nlinarith

end ZSL26T3

theorem solution (m h : ℕ) (s : Fin m → ℝ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i)
    (hmono : StrictMono s) :
    Zhang2026SptLpt.UpperCmax s h (Zhang2026SptLpt.UT s h (by omega)) :=
  ZSL26T3.main m h s hh hhm hs hmono
