-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.global_cut_needs_reversal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:38:28.137126+00:00
-- url     : https://prove2.me/submissions/d44df367-c86a-452d-8ea8-f96860f99a01

import Theorems.hex_e3.hex_39.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_network
import Theorems.hex_dc.hex_e7.Thm_ChenCapacityTerminals_Exact_reverse_cut_complement
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma tg_cut_nonneg (G : Network) (hV : G.Valid) (X : Finset ℕ) : 0 ≤ cut G X := by
  unfold cut weight
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact (hV a ha).2.2
  · exact le_rfl

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ) (hP : 0 < P) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- the oracle's r-to-h shore in the reversal, complemented back
    let Y : Finset ℕ := (O ⟨reverseNetwork G, 0, 1⟩).shore
    -- every rooted sink side of G costs at least 17 ...
    (∀ X, RootSide G 0 X → 17 ≤ cut G X) ∧
    -- ... but the complement of the reversal's answer is a global minimum cut of value 0,
    -- whose sink side contains the root
    0 ∈ G.vertices \ Y ∧ cut G (G.vertices \ Y) = 0 ∧ OptimalGlobal G (G.vertices \ Y) := by
  intro e G Y
  have he : Function.Injective e := by
    intro x y hxy
    rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩ <;>
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hxy
    · cases x <;> cases y <;> simp_all
    · cases x <;> split_ifs at hxy <;> omega
    · cases y <;> split_ifs at hxy <;> omega
    · have : (i : ℕ) = j ∧ x = y := by
        cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy <;>
          first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
      rw [Fin.ext this.1, this.2]
  obtain ⟨hV, hpair, -, -, -⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_network P
  have h0 : (0 : ℕ) ∈ G.vertices := mem_image.2 ⟨.inl false, mem_univ _, by simp [e]⟩
  have h1 : (1 : ℕ) ∈ G.vertices := mem_image.2 ⟨.inl true, mem_univ _, by simp [e]⟩
  have hRV : (reverseNetwork G).Valid := by
    intro a ha
    simp only [reverseNetwork, List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    exact ⟨(hV a' ha').2.1, (hV a' ha').1, (hV a' ha').2.2⟩
  -- h has no outgoing capacity, so V \ {h} is a zero cut
  have hzero : cut G (G.vertices \ {1}) = 0 := by
    unfold cut weight
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    simp only [G, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_univ, true_and] at ha
    obtain ⟨u, v, rfl⟩ := ha
    split_ifs with hc
    · obtain ⟨hu, -⟩ := hc
      have hu1 : e u = 1 := by
        rw [mem_sdiff] at hu
        by_contra hne
        exact hu.2 (mem_sdiff.2 ⟨mem_image_of_mem e (mem_univ u), by simpa using hne⟩)
      have : u = .inl true := he (by rw [hu1]; simp [e])
      subst this
      simp
    · rfl
  have hQ : (⟨reverseNetwork G, 0, 1⟩ : ExactQuery).Valid := ⟨hRV, h0, h1, by norm_num⟩
  have hopt : OptimalPair (reverseNetwork G) 0 1 Y :=
    flowCutAnswer_optimal (reverseNetwork G) 0 1 _ _ (hO _ hQ).2
  have hside1 : PairSide (reverseNetwork G) 0 1 {1} :=
    ⟨⟨singleton_subset_iff.2 h1, singleton_nonempty _, by simp⟩, mem_singleton_self _⟩
  have hY0 : cut (reverseNetwork G) Y ≤ 0 := by
    have hc1 : cut (reverseNetwork G) {1} = 0 := by
      rw [ChenCapacityTerminals.Exact.reverse_cut_complement G hV, hzero]
    linarith [hopt.2 _ hside1]
  have hcut : cut G (G.vertices \ Y) = 0 := by
    rw [← ChenCapacityTerminals.Exact.reverse_cut_complement G hV]
    exact le_antisymm hY0 (tg_cut_nonneg _ hRV Y)
  have h0Y : (0 : ℕ) ∈ G.vertices \ Y := mem_sdiff.2 ⟨h0, hopt.1.1.2.2⟩
  have hglob : GlobalSide G (G.vertices \ Y) := by
    refine ⟨sdiff_subset, ⟨0, h0Y⟩, fun h => ?_⟩
    have h1Y : (1 : ℕ) ∈ Y := hopt.1.2
    have : (1 : ℕ) ∈ G.vertices \ Y := by rw [h]; exact h1
    exact (mem_sdiff.1 this).2 h1Y
  refine ⟨fun X hX => ?_, h0Y, hcut, hglob, fun Z _ => ?_⟩
  · obtain ⟨hR, hv⟩ := hpair ⟨0, hP⟩
    rw [← hv]; exact hR.2 X hX
  · rw [hcut]; exact tg_cut_nonneg G hV Z
