-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.overlapping_every_recursion_node
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:46:18.55346+00:00
-- url     : https://prove2.me/submissions/7006f923-5a61-4cac-a704-36e289526130

import Theorems.hex_f1.hex_d1.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_objective
import Theorems.hex_79.hex_db.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_network
import Theorems.hex_20.hex_56.Thm_ChenCapacityTerminals_Exact_Batch_lemma_3_1_one_oracle_call
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma fe_cut_empty (G : Network) : cut G ∅ = 0 := by
  unfold cut weight; simp

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- every recursion node: a region C containing x, and its restriction R (external tails to q)
    ∀ C ⊆ ({1, 2, 3, 4, 5} : Finset ℕ), 5 ∈ C →
      let R : Network := ⟨insert 0 C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else 0, e.head, e.capacity⟩)⟩
      -- the Lemma 3.1 call at U = 5 for any nonempty group J of its terminals returns {x} ∪ J ...
      (∀ J ⊆ C.erase 5, J.Nonempty → (O ⟨enclosureNetwork R J 5 z, 0, z⟩).shore.erase z = insert 5 J) ∧
      -- ... and at a leaf {t}, the sink side {t, x} is a minimum q-to-t side of the restriction,
      -- of the original value two
      (∀ t ∈ C.erase 5, OptimalPair R 0 t {t, 5} ∧ cut R {t, 5} = 2) := by
  intro cap G C hC h5C R
  obtain ⟨hV, -, -, hpair⟩ := ChenCapacityTerminals.Exact.Batch.overlapping_regions_network
  obtain ⟨-, -, hobjJ⟩ := ChenCapacityTerminals.Exact.Batch.overlapping_regions_objective
  have hGv : G.vertices = {0, 1, 2, 3, 4, 5} := by
    show (univ : Finset (Fin 6)).image Fin.val = _
    decide
  have hCV : C ⊆ G.vertices := hC.trans (by rw [hGv]; decide)
  have hC0 : (0 : ℕ) ∉ C := fun h => by have := hC h; simp at this
  obtain ⟨hres, -, -⟩ := ChenCapacityTerminals.Exact.redirect_restriction G 0 C (fun _ => 0) hV hC0
  have hres' : ∀ X ⊆ C, cut R X = cut G X := hres
  have hRV : R.Valid := by
    intro a ha
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨a', ⟨ha'G, ha'C⟩, rfl⟩ := ha
    refine ⟨?_, mem_insert_of_mem ha'C, (hV a' ha'G).2.2⟩
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  have hRverts : R.vertices \ {0} = C := by
    ext n; simp only [R, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact absurd h hn
      · exact h
    · intro h; exact ⟨Or.inr h, fun h0 => hC0 (h0 ▸ h)⟩
  have hzR : z ∉ R.vertices := by
    intro h
    rcases mem_insert.1 h with h | h
    · omega
    · have := hC h; simp only [mem_insert, mem_singleton] at this; omega
  have hroot : ∀ X ⊆ C, X.Nonempty → RootSide G 0 X := fun X hX hne =>
    ⟨hX.trans hCV, hne, fun h => hC0 (hX h)⟩
  have hterm : C.erase 5 ⊆ ({1, 2, 3, 4} : Finset ℕ) := by
    intro n hn
    obtain ⟨hn5, hnC⟩ := mem_erase.1 hn
    have := hC hnC
    simp only [mem_insert, mem_singleton] at this ⊢
    omega
  refine ⟨fun J hJ hJne => ?_, fun t ht => ?_⟩
  · have hJ4 : J ⊆ ({1, 2, 3, 4} : Finset ℕ) := hJ.trans hterm
    have hJC : J ⊆ C := hJ.trans (erase_subset _ _)
    have hJ5 : (5 : ℕ) ∉ J := fun h => by have := hJ4 h; simp at this
    obtain ⟨-, hEnc, -⟩ := ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call O hO R hRV 0
      (mem_insert_self _ _) J (by rw [hRverts]; exact hJC) 5 (by norm_num) z hzR (fun _ => 0)
    set B := (O ⟨enclosureNetwork R J 5 z, 0, z⟩).shore.erase z with hBdef
    have hBC : B ⊆ C := by rw [← hRverts]; exact hEnc.1
    have hmin : ∀ X ⊆ C, cut G B - 5 * ((J ∩ B).card : ℝ) ≤ cut G X - 5 * ((J ∩ X).card : ℝ) := by
      intro X hX
      have := hEnc.2 X (by rw [hRverts]; exact hX)
      unfold enclosureObjective at this
      rw [hres' B hBC, hres' X hX] at this
      exact this
    have hY : insert 5 J ⊆ C := insert_subset h5C hJC
    have hYroot := hroot _ hY (insert_nonempty _ _)
    have hYobj : cut G (insert 5 J) - 5 * ((J ∩ insert 5 J).card : ℝ) =
        1 + ((((insert 5 J).erase 5) \ J).card : ℝ) - 4 * ((J ∩ insert 5 J).card : ℝ) :=
      (hobjJ J hJ4 _ hYroot).2 (mem_insert_self _ _)
    rw [erase_insert hJ5, show J \ J = ∅ by simp, card_empty,
      show J ∩ insert 5 J = J from inter_eq_left.2 (subset_insert _ _)] at hYobj
    have hBle := hmin _ hY
    rw [show J ∩ insert 5 J = J from inter_eq_left.2 (subset_insert _ _), hYobj] at hBle
    simp only [Nat.cast_zero, add_zero] at hBle
    have hJc : (1 : ℝ) ≤ J.card := by exact_mod_cast hJne.card_pos
    have hBne : B.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rw [he] at hBle
      simp only [inter_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero, fe_cut_empty] at hBle
      linarith
    have hB : RootSide G 0 B := hroot B hBC hBne
    have h5 : 5 ∈ B := by
      by_contra h5
      have : 0 ≤ cut G B - 5 * ((J ∩ B).card : ℝ) := (hobjJ J hJ4 B hB).1 h5
      linarith
    have hBobj : cut G B - 5 * ((J ∩ B).card : ℝ) =
        1 + (((B.erase 5) \ J).card : ℝ) - 4 * ((J ∩ B).card : ℝ) := (hobjJ J hJ4 B hB).2 h5
    rw [hBobj] at hBle
    have hcap : (J ∩ B).card ≤ J.card := card_le_card inter_subset_left
    have hcap' : ((J ∩ B).card : ℝ) ≤ J.card := by exact_mod_cast hcap
    have hd0 : (((B.erase 5) \ J).card : ℝ) = 0 := by
      have : (0 : ℝ) ≤ (((B.erase 5) \ J).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hJB : ((J ∩ B).card : ℝ) = J.card := by
      have : (0 : ℝ) ≤ (((B.erase 5) \ J).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hsd : (B.erase 5) \ J = ∅ := by
      rw [← card_eq_zero]; exact_mod_cast hd0
    have hJsub : J ⊆ B := by
      have h1 : J ∩ B = J := eq_of_subset_of_card_le inter_subset_left (by exact_mod_cast hJB.ge)
      rw [← h1]; exact inter_subset_right
    ext n
    constructor
    · intro hn
      by_cases hn5 : n = 5
      · rw [hn5]; exact mem_insert_self _ _
      · apply mem_insert_of_mem
        by_contra hnJ
        have : n ∈ (B.erase 5) \ J := mem_sdiff.2 ⟨mem_erase.2 ⟨hn5, hn⟩, hnJ⟩
        rw [hsd] at this
        exact absurd this (notMem_empty n)
    · intro hn
      rcases mem_insert.1 hn with rfl | hn
      · exact h5
      · exact hJsub hn
  · have ht4 := hterm ht
    have htC : t ∈ C := (mem_erase.1 ht).2
    have hsub : ({t, 5} : Finset ℕ) ⊆ C := insert_subset htC (singleton_subset_iff.2 h5C)
    obtain ⟨hopt, hval⟩ := hpair t ht4
    have hval' : cut R {t, 5} = 2 := by rw [hres' _ hsub]; exact hval
    refine ⟨⟨⟨⟨?_, insert_nonempty _ _, fun h => hC0 (hsub h)⟩, mem_insert_self _ _⟩, fun Y hY => ?_⟩, hval'⟩
    · intro n hn; exact mem_insert_of_mem (hsub hn)
    · obtain ⟨⟨hYV, hYne, hY0⟩, htY⟩ := hY
      have hYC : Y ⊆ C := by
        intro m hm
        have := hYV hm
        simp only [R, mem_insert] at this
        rcases this with h | h
        · exact absurd (h ▸ hm) hY0
        · exact h
      rw [hres' _ hsub, hres' _ hYC]
      exact hopt.2 Y ⟨⟨hYC.trans hCV, hYne, hY0⟩, htY⟩
