-- Prove2me | solution 1 for AutobidInapprox.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:19:19.244432+00:00
-- url     : https://prove2.me/submissions/edd052fa-7901-401f-a772-c6289eae8aff

import Mathlib
import Definitions.hex_81.hex_4f.Def_AutobidInapprox_Extension

noncomputable section
open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace AutobidInapprox.Instance
variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

theorem lib_highestOther_nonneg (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem lib_bid_le_highestOther (m : N → ℝ) {i i' : N} (h : i' ≠ i) (j : S) :
    I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem lib_highestOther_le (m : N → ℝ) (i : N) (j : S) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) : I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem lib_highestOther_eq (m : N → ℝ) (i i' : N) (h : i' ≠ i) (j : S)
    (hc : 0 ≤ I.bid m i' j) (hle : ∀ i'', i'' ≠ i → I.bid m i'' j ≤ I.bid m i' j) :
    I.highestOther m i j = I.bid m i' j :=
  le_antisymm (I.lib_highestOther_le m i j hc hle) (I.lib_bid_le_highestOther m h j)

theorem lib_price_ge_highestOther (m : N → ℝ) (i : N) (j : S) :
    I.highestOther m i j ≤ I.price m i j := le_max_right _ _

theorem lib_price_ge_reserve (m : N → ℝ) (i : N) (j : S) :
    I.effReserve i j ≤ I.price m i j := le_max_left _ _

theorem lib_price_eq_of_zero (m : N → ℝ) (i : N) (j : S) (h : I.effReserve i j = 0) :
    I.price m i j = I.highestOther m i j := by
  unfold price; rw [h]; exact max_eq_right (I.lib_highestOther_nonneg m i j)

section eq
variable {I} {m : N → ℝ} {x : N → S → ℝ}

theorem lib_m_ge (h : I.IsEquilibrium m x) (i : N) : 1 ≤ m i := (h.1 i).1
theorem lib_m_le (h : I.IsEquilibrium m x) (i : N) : m i ≤ I.M := (h.1 i).2
theorem lib_x_nonneg (h : I.IsEquilibrium m x) (i : N) (j : S) : 0 ≤ x i j := (h.2.1 i j).1
theorem lib_x_le_one (h : I.IsEquilibrium m x) (i : N) (j : S) : x i j ≤ 1 := (h.2.1 i j).2
theorem lib_top_of_pos (h : I.IsEquilibrium m x) {i : N} {j : S} (hx : 0 < x i j) :
    I.IsTopBid m i j := (h.2.2.1 i j hx).1
theorem lib_res_of_pos (h : I.IsEquilibrium m x) {i : N} {j : S} (hx : 0 < x i j) :
    I.effReserve i j ≤ I.bid m i j := (h.2.2.1 i j hx).2
theorem lib_x_zero_of_lt (h : I.IsEquilibrium m x) {i i' : N} {j : S}
    (hlt : I.bid m i j < I.bid m i' j) : x i j = 0 := by
  rcases (lib_x_nonneg h i j).lt_or_eq with hx | hx
  · exact absurd ((lib_top_of_pos h hx) i') (not_le.2 hlt)
  · exact hx.symm
theorem lib_sum_le (h : I.IsEquilibrium m x) (j : S) : ∑ i, x i j ≤ 1 := (h.2.2.2.1 j).1
theorem lib_ros (h : I.IsEquilibrium m x) (i : N) :
    ∑ j, x i j * I.price m i j ≤ ∑ j, x i j * I.val i j := h.2.2.2.2.1 i
theorem lib_pacing (h : I.IsEquilibrium m x) (i : N) (hi : m i ≠ I.M) :
    ∑ j, x i j * I.val i j = ∑ j, x i j * I.price m i j := h.2.2.2.2.2 i hi

/-- Some autobidder has a highest bid on every item (when there is an autobidder). -/
theorem lib_exists_top [Nonempty N] (m : N → ℝ) (j : S) : ∃ i, I.IsTopBid m i j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j) Finset.univ_nonempty
  exact ⟨i, fun i' => hi i' (Finset.mem_univ _)⟩

/-- An item whose top bidders face no reserve price is fully allocated. -/
theorem lib_sum_eq_one (h : I.IsEquilibrium m x) (j : S) (i : N) (hi : I.IsTopBid m i j)
    (hr : I.effReserve i j = 0) : ∑ i, x i j = 1 := by
  rcases (lib_sum_le h j).lt_or_eq with hlt | heq
  · have := ((h.2.2.2.1 j).2 hlt i hi).1; rw [hr] at this; exact absurd this (lt_irrefl 0)
  · exact heq
end eq

end AutobidInapprox.Instance


namespace AutobidInapprox

theorem ext_sum_restrict {S S' : Type} [Fintype S] [Fintype S'] (eS : S ↪ S') (f : S' → ℝ)
    (hf : ∀ j', j' ∉ Set.range eS → f j' = 0) : ∑ j', f j' = ∑ j, f (eS j) := by
  rw [← Finset.sum_map Finset.univ eS f]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j' _ hj'
  apply hf
  rintro ⟨j, rfl⟩
  exact hj' (Finset.mem_map_of_mem _ (Finset.mem_univ j))

theorem ext_x_zero {N' S' : Type} [Fintype N'] [Fintype S'] {I' : Instance N' S'} {A : Set N'}
    {B : Set S'} (hnw : I'.NeverWins A B) {m : N' → ℝ} {x : N' → S' → ℝ}
    (heq : I'.IsEquilibrium m x) {i : N'} (hi : i ∈ A) {j : S'} (hj : j ∈ B) : x i j = 0 := by
  rcases (Instance.lib_x_nonneg heq i j).lt_or_eq with h | h
  · exact absurd (heq.2.2.1 i j h) (hnw m (fun k => heq.1 k) i hi j hj)
  · exact h.symm

end AutobidInapprox

open AutobidInapprox AutobidInapprox.Instance in
theorem solution {N S N' S' : Type} [Fintype N] [Fintype S] [Fintype N'] [Fintype S']
    (I : Instance N S) (I' : Instance N' S') (eN : N ↪ N') (eS : S ↪ S') (hI : I.Valid)
    (hI' : I'.Valid) (hext : IsConservativeExt I I' eN eS) (m : N' → ℝ) (x : N' → S' → ℝ)
    (heq : I'.IsEquilibrium m x) :
    I.IsEquilibrium (fun i => m (eN i)) (fun i j => x (eN i) (eS j)) := by
  set mr : N → ℝ := fun i => m (eN i) with hmr
  have hbid : ∀ i j, I'.bid m (eN i) (eS j) = I.bid mr i j := by
    intro i j; simp [Instance.bid, hmr, hext.val_eq]
  have hres : ∀ i j, I'.effReserve (eN i) (eS j) = I.effReserve i j := by
    intro i j; simp [Instance.effReserve, hext.reserve_eq, hext.signal_eq]
  -- new bidders never get old items, old bidders never get new items
  have hxnew : ∀ i', i' ∉ Set.range eN → ∀ j, x i' (eS j) = 0 := fun i' hi' j =>
    ext_x_zero hext.new_never_old heq hi' (Set.mem_range_self j)
  have hxold : ∀ i j', j' ∉ Set.range eS → x (eN i) j' = 0 := fun i j' hj' =>
    ext_x_zero hext.old_never_new heq (Set.mem_range_self i) hj'
  have hsumN : ∀ j, ∑ i', x i' (eS j) = ∑ i, x (eN i) (eS j) := fun j =>
    ext_sum_restrict eN (fun i' => x i' (eS j)) (fun i' hi' => hxnew i' hi' j)
  have hval_nonneg : ∀ i j, 0 ≤ I.val i j := hI.1
  have hbid_nonneg : ∀ i j, 0 ≤ I.bid mr i j := fun i j =>
    mul_nonneg (le_trans zero_le_one (lib_m_ge heq (eN i))) (hval_nonneg i j)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [← hext.M_eq]; exact heq.1 (eN i)
  · intro i j; exact heq.2.1 (eN i) (eS j)
  · intro i j hx
    obtain ⟨htop, hr⟩ := heq.2.2.1 (eN i) (eS j) hx
    refine ⟨?_, ?_⟩
    · intro i''; rw [← hbid, ← hbid]; exact htop (eN i'')
    · rw [← hres, ← hbid]; exact hr
  · intro j
    obtain ⟨h1, h2⟩ := heq.2.2.2.1 (eS j)
    rw [hsumN] at h1 h2
    refine ⟨h1, fun hlt i htopI => ?_⟩
    -- the overall top bidder in I'
    haveI : Nonempty N' := ⟨eN i⟩
    obtain ⟨n, hn⟩ := I'.lib_exists_top m (eS j)
    by_cases hcase : I'.bid m n (eS j) ≤ I.bid mr i j
    · -- i is a top bidder in I'
      have htop' : I'.IsTopBid m (eN i) (eS j) := by
        intro i''; rw [hbid]; exact le_trans (hn i'') hcase
      have := h2 hlt (eN i) htop'
      rw [hres, hbid] at this; exact this
    · push Not at hcase
      -- the price seen by i is at least the bid of n
      have hn_ne : n ≠ eN i := by
        intro h; rw [h, hbid] at hcase; exact lt_irrefl _ hcase
      have hp1 : I'.bid m n (eS j) ≤ I'.price m (eN i) (eS j) :=
        le_trans (I'.lib_bid_le_highestOther m hn_ne (eS j)) (le_max_right _ _)
      rw [hext.old_price_eq] at hp1
      have hho : I.highestOther mr i j ≤ I.bid mr i j :=
        I.lib_highestOther_le mr i j (hbid_nonneg i j) (fun i'' _ => htopI i'')
      have hp2 : I.effReserve i j ≥ I'.bid m n (eS j) := by
        unfold Instance.price at hp1
        rcases le_total (I.effReserve i j) (I.highestOther mr i j) with h | h
        · rw [max_eq_right h] at hp1; linarith
        · rw [max_eq_left h] at hp1; exact hp1
      exact ⟨by linarith [hbid_nonneg i j], by linarith⟩
  · intro i
    have h := heq.2.2.2.2.1 (eN i)
    rw [ext_sum_restrict eS (fun j' => x (eN i) j' * I'.price m (eN i) j')
        (fun j' hj' => by simp [hxold i j' hj']),
      ext_sum_restrict eS (fun j' => x (eN i) j' * I'.val (eN i) j')
        (fun j' hj' => by simp [hxold i j' hj'])] at h
    simpa [hext.old_price_eq, hext.val_eq, hmr] using h
  · intro i hi
    have h := heq.2.2.2.2.2 (eN i) (by rw [hext.M_eq]; exact hi)
    rw [ext_sum_restrict eS (fun j' => x (eN i) j' * I'.price m (eN i) j')
        (fun j' hj' => by simp [hxold i j' hj']),
      ext_sum_restrict eS (fun j' => x (eN i) j' * I'.val (eN i) j')
        (fun j' hj' => by simp [hxold i j' hj'])] at h
    simpa [hext.old_price_eq, hext.val_eq, hmr] using h
