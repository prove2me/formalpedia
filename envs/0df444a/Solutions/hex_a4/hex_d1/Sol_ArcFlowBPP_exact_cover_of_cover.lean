-- Prove2me | solution 1 for ArcFlowBPP.exact_cover_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:36:57.845059+00:00
-- url     : https://prove2.me/submissions/650ba1d2-a322-4165-86e0-048c0565922b

import Mathlib
import Definitions.hex_d6.hex_73.Def_ArcFlowBPP_RemovalClosed
import Definitions.hex_60.hex_0d.Def_ArcFlowBPP_coverage
import Definitions.hex_ad.hex_99.Def_ArcFlowBPP_numRolls
import Definitions.hex_20.hex_81.Def_ArcFlowBPP_GGFeasible

namespace ArcFlowBPPExactCover
open ArcFlowBPP Classical

variable {m : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [ExistsAddOfLE R]

lemma cov_add (x y : (Fin m → ℕ) →₀ R) (i : Fin m) :
    coverage (x + y) i = coverage x i + coverage y i := by
  unfold coverage
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma cov_single (p : Fin m → ℕ) (c : R) (i : Fin m) :
    coverage (Finsupp.single p c) i = (p i : R) * c := by
  unfold coverage; simp

lemma rolls_add (x y : (Fin m → ℕ) →₀ R) : numRolls (x + y) = numRolls x + numRolls y := by
  unfold numRolls
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma rolls_single (p : Fin m → ℕ) (c : R) : numRolls (Finsupp.single p c) = c := by
  unfold numRolls; simp

noncomputable def cnt (x : (Fin m → ℕ) →₀ R) : ℕ := ∑ p ∈ x.support, ∑ j, p j

noncomputable def exc (b : Fin m → ℕ) (x : (Fin m → ℕ) →₀ R) : ℕ :=
  (Finset.univ.filter fun i => (b i : R) < coverage x i).card

theorem main (P : Set (Fin m → ℕ)) (hP : RemovalClosed P) (b : Fin m → ℕ) :
    ∀ k n (x : (Fin m → ℕ) →₀ R), exc b x = k → cnt x = n → GGFeasible R P b x →
      ∃ x', GGFeasible R P b x' ∧ (∀ i, coverage x' i = b i) ∧ numRolls x' ≤ numRolls x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro x hk hn hx
  by_cases hall : ∀ i, coverage x i ≤ b i
  · exact ⟨x, hx, fun i => le_antisymm (hall i) (hx.2.1 i), le_rfl⟩
  push_neg at hall
  obtain ⟨i, hi⟩ := hall
  obtain ⟨p, hpS, hpi⟩ : ∃ p ∈ x.support, 1 ≤ p i := by
    by_contra hcon
    push_neg at hcon
    have h0 : coverage x i = 0 := by
      unfold coverage Finsupp.sum
      apply Finset.sum_eq_zero
      intro p hp
      simp [show p i = 0 by have := hcon p hp; omega]
    rw [h0] at hi
    exact absurd hi (not_lt.2 (Nat.cast_nonneg _))
  set q := p - Pi.single i 1 with hq
  have hqj : ∀ j, j ≠ i → q j = p j := by
    intro j hj; simp [hq, Pi.single_apply, hj]
  have hqi : (q i : R) + 1 = p i := by
    have : q i + 1 = p i := by simp [hq]; omega
    exact_mod_cast this
  have hqsum : ∑ j, q j + 1 = ∑ j, p j := by
    have : p = q + Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hq]; omega
      · simp [hq, Pi.single_apply, hj]
    conv_rhs => rw [this]
    simp [Finset.sum_add_distrib]
  have hpP : p ∈ P := hx.1 hpS
  have hqP : q ≠ 0 → q ∈ P := fun h => (hP p hpP i hpi).resolve_right h
  have hxdec : x = x.erase p + Finsupp.single p (x p) := by
    rw [add_comm, Finsupp.single_add_erase]
  have hxnn := hx.2.2
  -- the step
  have step : ∀ t s : R, 0 ≤ t → 0 ≤ s → x p = t + s →
      let y : (Fin m → ℕ) →₀ R := if q = 0 then 0 else Finsupp.single q t
      let x' := x.erase p + Finsupp.single p s + y
      (∀ j, j ≠ i → coverage x' j = coverage x j) ∧ coverage x' i + t = coverage x i ∧
      numRolls x' ≤ numRolls x ∧ ↑x'.support ⊆ P ∧ (∀ p', 0 ≤ x' p') := by
    intro t s ht hs hts y x'
    have hcy : ∀ j, coverage y j = (q j : R) * t := by
      intro j
      by_cases h0 : q = 0
      · simp [y, h0, coverage]
      · simp [y, h0, cov_single]
    have hcx : ∀ j, coverage x j = coverage (x.erase p) j + (p j : R) * (t + s) := by
      intro j
      conv_lhs => rw [hxdec]
      rw [cov_add, cov_single, hts]
    have hcx' : ∀ j, coverage x' j = coverage (x.erase p) j + (p j : R) * s + (q j : R) * t := by
      intro j
      simp only [x', cov_add, cov_single, hcy]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [hcx', hcx, hqj j hj]; ring
    · rw [hcx', hcx, ← hqi]; ring
    · have hry : numRolls y ≤ t := by
        by_cases h0 : q = 0
        · simp [y, h0, numRolls, ht]
        · simp [y, h0, rolls_single]
      have : numRolls x = numRolls (x.erase p) + (t + s) := by
        conv_lhs => rw [hxdec]
        rw [rolls_add, rolls_single, hts]
      rw [this]
      simp only [x', rolls_add, rolls_single]
      calc _ ≤ numRolls (x.erase p) + s + t := add_le_add (le_refl _) hry
        _ = _ := by ring
    · intro p' hp'
      have hp' : x' p' ≠ 0 := Finsupp.mem_support_iff.mp hp'
      by_cases h1 : p' = p
      · exact h1 ▸ hpP
      by_cases hxp : x p' = 0
      · by_cases h0 : q = 0
        · exfalso; apply hp'
          simp [x', y, h0, h1, Finsupp.single_apply, Ne.symm h1, hxp]
        · by_cases h2 : p' = q
          · exact h2 ▸ hqP h0
          · exfalso; apply hp'
            simp [x', y, h0, h1, Finsupp.single_apply, Ne.symm h1, Ne.symm h2, hxp]
      · exact hx.1 (Finsupp.mem_support_iff.mpr hxp)
    · intro p'
      have h1 : 0 ≤ (x.erase p) p' := by
        rw [Finsupp.erase_apply]; split_ifs <;> simp [hxnn]
      have h2 : 0 ≤ (Finsupp.single p s) p' := by
        rw [Finsupp.single_apply]; split_ifs <;> simp [hs]
      have h3 : 0 ≤ y p' := by
        by_cases h0 : q = 0
        · simp [y, h0]
        · simp only [y, h0, if_false, Finsupp.single_apply]; split_ifs <;> simp [ht]
      simp only [x', Finsupp.add_apply]
      exact add_nonneg (add_nonneg h1 h2) h3
  obtain ⟨E, hE⟩ := exists_add_of_le hi.le
  have hE0 : 0 < E := by
    have : (b i : R) + 0 < b i + E := by rw [add_zero, ← hE]; exact hi
    exact lt_of_add_lt_add_left this
  have hfilt : ∀ x' : (Fin m → ℕ) →₀ R, (∀ j, j ≠ i → coverage x' j = coverage x j) →
      (Finset.univ.filter fun j => (b j : R) < coverage x' j) ⊆
        (Finset.univ.filter fun j => (b j : R) < coverage x j) := by
    intro x' h j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · subst hji; exact hi
    · rwa [h j hji] at hj
  rcases le_or_gt (x p) E with hA | hB
  · obtain ⟨h1, h2, h3, h4, h5⟩ := step (x p) 0 (hxnn p) le_rfl (by simp)
    set y : (Fin m → ℕ) →₀ R := if q = 0 then 0 else Finsupp.single q (x p) with hy
    set x' := x.erase p + Finsupp.single p 0 + y with hx'
    have hfeas : GGFeasible R P b x' := by
      refine ⟨h4, ?_, h5⟩
      intro j
      by_cases hj : j = i
      · subst hj
        obtain ⟨u, hu⟩ := exists_add_of_le hA
        have : coverage x' j + x p = (b j + u) + x p := by
          rw [h2, hE, hu]; ring
        rw [add_right_cancel this]
        exact le_add_of_nonneg_right (by
          have : x p + 0 ≤ x p + u := by rw [add_zero, ← hu]; exact hA
          exact le_of_add_le_add_left this)
      · rw [h1 j hj]; exact hx.2.1 j
    have hexc : exc b x' ≤ k := hk ▸ Finset.card_le_card (hfilt x' h1)
    have hsupp : x'.support ⊆ insert q (x.support.erase p) := by
      intro p' hp'
      have hp' : x' p' ≠ 0 := Finsupp.mem_support_iff.mp hp'
      rw [Finset.mem_insert, Finset.mem_erase, Finsupp.mem_support_iff]
      by_contra hc
      push_neg at hc
      apply hp'
      by_cases h1 : p' = p
      · subst h1
        by_cases h0 : q = 0
        · simp [x', y, h0]
        · simp [x', y, h0, Finsupp.single_apply, Ne.symm hc.1]
      · have := hc.2 h1
        by_cases h0 : q = 0
        · simp [x', y, h0, h1, Finsupp.single_apply, Ne.symm h1, this]
        · simp [x', y, h0, h1, Finsupp.single_apply, Ne.symm h1, Ne.symm hc.1, this]
    have hcnt : cnt x' < n := by
      rw [← hn]
      unfold cnt
      have e1 := Finset.sum_erase_add x.support (fun p => ∑ j, p j) hpS
      have e2 : ∑ p ∈ x'.support, ∑ j, p j ≤ ∑ p ∈ insert q (x.support.erase p), ∑ j, p j :=
        Finset.sum_le_sum_of_subset hsupp
      have e3 : ∑ p ∈ insert q (x.support.erase p), ∑ j, p j ≤
          ∑ j, q j + ∑ p ∈ x.support.erase p, ∑ j, p j := by
        by_cases hm : q ∈ x.support.erase p
        · rw [Finset.insert_eq_of_mem hm]; omega
        · rw [Finset.sum_insert hm]
      omega
    have hroll := h3
    rcases lt_or_eq_of_le hexc with hlt | heq
    · obtain ⟨x'', h1', h2', h3'⟩ := ihk _ hlt (cnt x') x' rfl rfl hfeas
      exact ⟨x'', h1', h2', h3'.trans hroll⟩
    · obtain ⟨x'', h1', h2', h3'⟩ := ihn _ hcnt x' heq rfl hfeas
      exact ⟨x'', h1', h2', h3'.trans hroll⟩
  · obtain ⟨s, hs⟩ := exists_add_of_le hB.le
    have hs0 : 0 ≤ s := by
      have : E + 0 ≤ E + s := by rw [add_zero, ← hs]; exact hB.le
      exact le_of_add_le_add_left this
    obtain ⟨h1, h2, h3, h4, h5⟩ := step E s hE0.le hs0 hs
    set y : (Fin m → ℕ) →₀ R := if q = 0 then 0 else Finsupp.single q E with hy
    set x' := x.erase p + Finsupp.single p s + y with hx'
    have hci : coverage x' i = b i := add_right_cancel (h2.trans hE)
    have hfeas : GGFeasible R P b x' := by
      refine ⟨h4, ?_, h5⟩
      intro j
      by_cases hj : j = i
      · subst hj; rw [hci]
      · rw [h1 j hj]; exact hx.2.1 j
    have hexc : exc b x' < k := by
      rw [← hk]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hfilt x' h1, fun heq => ?_⟩
      have : i ∈ (Finset.univ.filter fun j => (b j : R) < coverage x j) := by simp [hi]
      rw [← heq] at this
      simp [hci] at this
    obtain ⟨x'', h1', h2', h3'⟩ := ihk _ hexc (cnt x') x' rfl rfl hfeas
    exact ⟨x'', h1', h2', h3'.trans h3⟩

end ArcFlowBPPExactCover

open ArcFlowBPP in
theorem solution {m : ℕ} (P : Set (Fin m → ℕ)) (hP : RemovalClosed P)
    (b : Fin m → ℕ) :
    (∀ x : (Fin m → ℕ) →₀ ℕ, GGFeasible ℕ P b x →
      ∃ x' : (Fin m → ℕ) →₀ ℕ, GGFeasible ℕ P b x' ∧ (∀ i, coverage x' i = b i) ∧
        numRolls x' ≤ numRolls x) ∧
    (∀ x : (Fin m → ℕ) →₀ ℝ, GGFeasible ℝ P b x →
      ∃ x' : (Fin m → ℕ) →₀ ℝ, GGFeasible ℝ P b x' ∧ (∀ i, coverage x' i = (b i : ℝ)) ∧
        numRolls x' ≤ numRolls x) :=
  ⟨fun x hx => by
    obtain ⟨x', h1, h2, h3⟩ := ArcFlowBPPExactCover.main P hP b _ _ x rfl rfl hx
    exact ⟨x', h1, fun i => by simpa using h2 i, h3⟩,
   fun x hx => ArcFlowBPPExactCover.main P hP b _ _ x rfl rfl hx⟩
