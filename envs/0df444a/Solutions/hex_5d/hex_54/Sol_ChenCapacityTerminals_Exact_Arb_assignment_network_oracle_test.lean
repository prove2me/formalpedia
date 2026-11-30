-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.assignment_network_oracle_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:02:01.580494+00:00
-- url     : https://prove2.me/submissions/5ee9d085-e5dc-490a-ba92-89f2b32e8999

import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem ap1_flat {α : Type} (l : List α) (f : α → List Arc) (φ : Arc → ℝ) :
    ((l.flatMap f).map φ).sum = (l.map fun a => ((f a).map φ).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The cut of the assignment network for a sink side avoiding the source. -/
theorem ap1_cut (V : Finset ℕ) (s z : ℕ) (q K : ℝ) (edges : List (ℕ × ℕ × ℕ × ℝ))
    (X : Finset ℕ) (hsX : s ∉ X) :
    let VA : Finset ℕ := insert s (insert z (V ∪ (edges.map fun e => e.1).toFinset))
    cut ⟨VA, (edges.flatMap fun e => [(⟨s, e.1, e.2.2.2⟩ : Arc), ⟨e.1, e.2.1, K⟩, ⟨e.1, e.2.2.1, K⟩]) ++
        V.toList.map fun v => (⟨v, z, q⟩ : Arc)⟩ X =
      (edges.map fun e => (if e.1 ∈ X then e.2.2.2 else 0) +
        ((if e.1 ∉ X ∧ e.2.1 ∈ X then K else 0) + (if e.1 ∉ X ∧ e.2.2.1 ∈ X then K else 0))).sum +
      (V.toList.map fun v => if v ∉ X ∧ z ∈ X then q else 0).sum := by
  intro VA
  unfold cut weight
  rw [List.map_append, List.sum_append, ap1_flat]
  have hsV : s ∈ VA := mem_insert_self _ _
  have hlV : ∀ e ∈ edges, e.1 ∈ VA := fun e he =>
    mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩))))
  have hvV : ∀ v ∈ V, v ∈ VA := fun v hv => mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hv))
  congr 1
  · apply congrArg
    apply List.map_congr_left
    intro e he
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mem_sdiff]
    simp only [hsV, hsX, not_false_eq_true, true_and, hlV e he]
  · apply congrArg
    simp only [List.map_map]
    apply List.map_congr_left
    intro v hv
    simp only [Function.comp_apply, mem_sdiff, hvV v (mem_toList.1 hv), true_and]

theorem ap1_sub {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem ap1_vpart (V X : Finset ℕ) (z : ℕ) (q : ℝ) (hz : z ∈ X) :
    (V.toList.map fun v => if v ∉ X ∧ z ∈ X then q else 0).sum = q * ((V \ X).card : ℝ) := by
  rw [Finset.sum_map_toList]
  simp only [hz, and_true]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.sdiff_eq_filter, mul_comm]

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (V : Finset ℕ) (s z : ℕ) (q : ℝ) (hq : 0 ≤ q)
    -- edge records (label of the edge-vertex, endpoint x, endpoint y, weight c)
    (edges : List (ℕ × ℕ × ℕ × ℝ))
    (hsV : s ∉ V) (hzV : z ∉ V) (hsz : s ≠ z)
    (hlab : ∀ e ∈ edges, e.1 ∉ V ∧ e.1 ≠ s ∧ e.1 ≠ z)
    (hnd : (edges.map fun e => e.1).Nodup)
    (hend : ∀ e ∈ edges, e.2.1 ∈ V ∧ e.2.2.1 ∈ V)
    (hc : ∀ e ∈ edges, 0 ≤ e.2.2.2) :
    -- capacity K exceeding the total weight c(E)
    let K : ℝ := (edges.map fun e => e.2.2.2).sum + 1
    -- the assignment network: s feeds c_e to each edge-vertex, which may send it to either
    -- endpoint on an arc of capacity K; each original vertex has an arc of capacity q to z
    let A : Network := ⟨insert s (insert z (V ∪ (edges.map fun e => e.1).toFinset)),
      (edges.flatMap fun e => [(⟨s, e.1, e.2.2.2⟩ : Arc), ⟨e.1, e.2.1, K⟩, ⟨e.1, e.2.2.1, K⟩]) ++
        V.toList.map fun v => (⟨v, z, q⟩ : Arc)⟩
    -- c(E[U]) = weight of the edges with both endpoints in U
    let inside : Finset ℕ → ℝ := fun U =>
      (edges.map fun e => if e.2.1 ∈ U ∧ e.2.2.1 ∈ U then e.2.2.2 else 0).sum
    -- one oracle call (A, s, z) is valid, and some source arc is unsaturated (the returned cut
    -- is below c(E)) iff some vertex set U carries more than q |U| of internal weight
    (⟨A, s, z⟩ : ExactQuery).Valid ∧
    (cut A (O ⟨A, s, z⟩).shore < (edges.map fun e => e.2.2.2).sum ↔
      ∃ U ⊆ V, q * (U.card : ℝ) < inside U) := by
  intro K A inside
  set C : ℝ := (edges.map fun e => e.2.2.2).sum with hCdef
  have hC0 : 0 ≤ C := List.sum_nonneg (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact hc e he)
  have hKC : C < K := by simp only [K]; linarith
  set VA : Finset ℕ := insert s (insert z (V ∪ (edges.map fun e => e.1).toFinset)) with hVA
  have hsVA : s ∈ VA := mem_insert_self _ _
  have hzVA : z ∈ VA := mem_insert_of_mem (mem_insert_self _ _)
  have hvVA : ∀ v ∈ V, v ∈ VA := fun v hv => mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hv))
  have hlVA : ∀ e ∈ edges, e.1 ∈ VA := fun e he =>
    mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩))))
  have hAV : A.Valid := by
    intro a ha
    simp only [A, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map, mem_toList,
      List.not_mem_nil, or_false] at ha
    rcases ha with ⟨e, he, h | h | h⟩ | ⟨v, hv, rfl⟩
    · subst h; exact ⟨hsVA, hlVA e he, hc e he⟩
    · subst h; exact ⟨hlVA e he, hvVA _ (hend e he).1, by simp only [K]; linarith⟩
    · subst h; exact ⟨hlVA e he, hvVA _ (hend e he).2, by simp only [K]; linarith⟩
    · exact ⟨hvVA v hv, hzVA, hq⟩
  have hQ : (⟨A, s, z⟩ : ExactQuery).Valid := ⟨hAV, hsVA, hzVA, hsz⟩
  refine ⟨hQ, ?_⟩
  have hopt : OptimalPair A s z (O ⟨A, s, z⟩).shore := flowCutAnswer_optimal A s z _ _ (hO _ hQ).2
  set X := (O ⟨A, s, z⟩).shore with hXdef
  have hsX : s ∉ X := hopt.1.1.2.2
  have hzX : z ∈ X := hopt.1.2
  have hcutX := ap1_cut V s z q K edges X hsX
  rw [ap1_vpart V X z q hzX] at hcutX
  have hterm_nn : ∀ (Y : Finset ℕ) (e : ℕ × ℕ × ℕ × ℝ), e ∈ edges → 0 ≤
      (if e.1 ∈ Y then e.2.2.2 else 0) +
        ((if e.1 ∉ Y ∧ e.2.1 ∈ Y then K else 0) + (if e.1 ∉ Y ∧ e.2.2.1 ∈ Y then K else 0)) := by
    intro Y e he
    have hK0 : 0 ≤ K := by linarith
    have := hc e he
    split_ifs <;> linarith
  constructor
  · intro hlt
    refine ⟨V \ X, sdiff_subset, ?_⟩
    -- an edge-vertex on the source side keeps both endpoints on the source side
    have hcl : ∀ e ∈ edges, e.1 ∉ X → e.2.1 ∉ X ∧ e.2.2.1 ∉ X := by
      intro e he hl
      by_contra hcon
      have hge : K ≤ (if e.1 ∈ X then e.2.2.2 else 0) +
          ((if e.1 ∉ X ∧ e.2.1 ∈ X then K else 0) + (if e.1 ∉ X ∧ e.2.2.1 ∈ X then K else 0)) := by
        have hK0 : 0 ≤ K := by linarith
        have := hc e he
        rw [not_and_or, not_not, not_not] at hcon
        rcases hcon with h | h <;> simp [hl, h] <;> split_ifs <;> linarith
      have hle := List.single_le_sum (fun x hx => by
          obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx; exact hterm_nn X e' he') _
        (List.mem_map.2 ⟨e, he, rfl⟩)
      have hV0 : 0 ≤ q * ((V \ X).card : ℝ) := mul_nonneg hq (Nat.cast_nonneg _)
      rw [hcutX] at hlt
      linarith
    have hlow : (edges.map fun e => e.2.2.2 -
        (if e.2.1 ∈ V \ X ∧ e.2.2.1 ∈ V \ X then e.2.2.2 else 0)).sum ≤
        (edges.map fun e => (if e.1 ∈ X then e.2.2.2 else 0) +
          ((if e.1 ∉ X ∧ e.2.1 ∈ X then K else 0) + (if e.1 ∉ X ∧ e.2.2.1 ∈ X then K else 0))).sum := by
      apply List.sum_le_sum
      intro e he
      have hce := hc e he
      have hK0 : 0 ≤ K := by linarith
      by_cases hl : e.1 ∈ X
      · simp only [hl, if_true, not_true_eq_false, false_and, if_false, add_zero]
        split_ifs <;> linarith
      · obtain ⟨hx, hy⟩ := hcl e he hl
        have hxU : e.2.1 ∈ V \ X := mem_sdiff.2 ⟨(hend e he).1, hx⟩
        have hyU : e.2.2.1 ∈ V \ X := mem_sdiff.2 ⟨(hend e he).2, hy⟩
        simp only [hl, hx, hy, hxU, hyU, and_self, if_true, if_false, false_and, and_false]
        linarith
    rw [ap1_sub] at hlow
    rw [hcutX] at hlt
    show q * ((V \ X).card : ℝ) <
      (edges.map fun e => if e.2.1 ∈ V \ X ∧ e.2.2.1 ∈ V \ X then e.2.2.2 else 0).sum
    linarith
  · rintro ⟨U, hUV, hUlt⟩
    -- the sink side: z, the vertices outside U, and the edge-vertices of edges not inside U
    set X' : Finset ℕ := insert z ((V \ U) ∪
      ((edges.filter fun e => ¬ (e.2.1 ∈ U ∧ e.2.2.1 ∈ U)).map fun e => e.1).toFinset) with hX'
    have hinj := List.inj_on_of_nodup_map hnd
    have hmemV : ∀ v ∈ V, (v ∈ X' ↔ v ∉ U) := by
      intro v hv
      simp only [hX', mem_insert, mem_union, mem_sdiff, List.mem_toFinset, List.mem_map, List.mem_filter]
      constructor
      · rintro (h | ⟨-, h⟩ | ⟨e, ⟨he, -⟩, hev⟩)
        · exact absurd (h ▸ hv) hzV
        · exact h
        · exact absurd (hev ▸ hv) (hlab e he).1
      · intro h; exact Or.inr (Or.inl ⟨hv, h⟩)
    have hmemL : ∀ e ∈ edges, (e.1 ∈ X' ↔ ¬ (e.2.1 ∈ U ∧ e.2.2.1 ∈ U)) := by
      intro e he
      simp only [hX', mem_insert, mem_union, mem_sdiff, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro (h | ⟨h, -⟩ | ⟨e', ⟨he', hne⟩, hee⟩)
        · exact absurd h (hlab e he).2.2
        · exact absurd h (hlab e he).1
        · have := hinj he' he hee
          subst this; exact hne
      · intro h; exact Or.inr (Or.inr ⟨e, ⟨he, h⟩, rfl⟩)
    have hsX' : s ∉ X' := by
      intro h
      simp only [hX', mem_insert, mem_union, mem_sdiff, List.mem_toFinset, List.mem_map, List.mem_filter] at h
      rcases h with h | ⟨h, -⟩ | ⟨e, ⟨he, -⟩, hes⟩
      · exact hsz h
      · exact hsV h
      · exact (hlab e he).2.1 hes
    have hzX' : z ∈ X' := mem_insert_self _ _
    have hside : PairSide A s z X' := by
      refine ⟨⟨?_, ⟨z, hzX'⟩, hsX'⟩, hzX'⟩
      intro x hx
      simp only [hX', mem_insert, mem_union, mem_sdiff, List.mem_toFinset, List.mem_map, List.mem_filter] at hx
      rcases hx with h | ⟨h, -⟩ | ⟨e, ⟨he, -⟩, rfl⟩
      · exact h ▸ hzVA
      · exact hvVA x h
      · exact hlVA e he
    have hcut' := ap1_cut V s z q K edges X' hsX'
    rw [ap1_vpart V X' z q hzX'] at hcut'
    have hVX' : V \ X' = U := by
      ext v
      simp only [mem_sdiff]
      constructor
      · rintro ⟨hv, h⟩; by_contra hU; exact h ((hmemV v hv).2 hU)
      · intro hU; exact ⟨hUV hU, fun h => (hmemV v (hUV hU)).1 h hU⟩
    have hEsum : (edges.map fun e => (if e.1 ∈ X' then e.2.2.2 else 0) +
        ((if e.1 ∉ X' ∧ e.2.1 ∈ X' then K else 0) + (if e.1 ∉ X' ∧ e.2.2.1 ∈ X' then K else 0))).sum =
        (edges.map fun e => e.2.2.2 - (if e.2.1 ∈ U ∧ e.2.2.1 ∈ U then e.2.2.2 else 0)).sum := by
      apply congrArg
      apply List.map_congr_left
      intro e he
      have hl := hmemL e he
      have hx := hmemV _ (hend e he).1
      have hy := hmemV _ (hend e he).2
      by_cases hin : e.2.1 ∈ U ∧ e.2.2.1 ∈ U
      · have h1 : e.1 ∉ X' := fun h => (hl.1 h) hin
        have h2 : e.2.1 ∉ X' := fun h => (hx.1 h) hin.1
        have h3 : e.2.2.1 ∉ X' := fun h => (hy.1 h) hin.2
        simp [h1, h2, h3, hin]
      · have h1 : e.1 ∈ X' := hl.2 hin
        simp [h1, hin]
    rw [hEsum, ap1_sub, hVX'] at hcut'
    have := hopt.2 X' hside
    show cut A X < C
    have hlt2 : cut A X' < C := by
      rw [show cut A X' = _ from hcut']
      show C - inside U + q * (U.card : ℝ) < C
      linarith
    linarith
