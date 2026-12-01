-- Prove2me | solution 1 for SparseDisc.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T03:04:10.754675+00:00
-- url     : https://prove2.me/submissions/a98abe4d-ef5f-4b82-bea1-732b62f39332

import Definitions.hex_ba.hex_f0.Def_SparseDisc_IsOneLipschitz
import Definitions.hex_13.hex_1a.Def_SparseDisc_relevant
import Definitions.hex_8a.hex_74.Def_SparseDisc_DiscLE
import Definitions.hex_87.hex_49.Def_SparseDisc_imbalance
import Definitions.hex_75.hex_79.Def_SparseDisc_signVec
import Definitions.hex_43.hex_e3.Def_SparseDisc_relevantCoords
import Definitions.hex_5d.hex_6b.Def_SparseDisc_IsLip
import Definitions.hex_0b.hex_77.Def_SparseDisc_IsOdd

open SparseDisc
open scoped BigOperators

private def positive {ι : Type} [Fintype ι] (x : Cube ι) : Finset ι :=
  Finset.univ.filter (fun j => x j = 1)

private theorem mem_positive {ι : Type} [Fintype ι] (x : Cube ι) (j : ι) :
    j ∈ positive x ↔ x j = 1 :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private def flipSign {ι : Type} [DecidableEq ι] (x : Cube ι) (j : ι) : Cube ι :=
  Function.update x j (-x j)

private theorem neg_unit_of_ne {u v : ℤˣ} (h : u ≠ v) : v = -u := by
  rcases Int.units_eq_one_or u with hu | hu <;>
    rcases Int.units_eq_one_or v with hv | hv <;> simp_all

private theorem positive_sign {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    positive (signVec S) = S := by
  ext j
  by_cases h : j ∈ S <;> simp [positive, signVec, h]

private theorem sign_positive {ι : Type} [Fintype ι] [DecidableEq ι] (x : Cube ι) :
    signVec (positive x) = x := by
  funext j
  rcases Int.units_eq_one_or (x j) with h | h <;> simp [positive, signVec, h]

private theorem positive_neg {ι : Type} [Fintype ι] [DecidableEq ι] (x : Cube ι) :
    positive (-x) = Finset.univ \ positive x := by
  ext j
  rcases Int.units_eq_one_or (x j) with h | h <;> simp [positive, h]

private theorem imbalance_eq {ι : Type} [Fintype ι] (f : Finset ι → ℝ) (x : Cube ι) :
    imbalance f x = f (positive x) - f (positive (-x)) := by
  have h : Finset.univ.filter (fun j => x j = -1) = positive (-x) := by
    ext j
    simp [positive, neg_eq_iff_eq_neg]
  change f (positive x) - f (Finset.univ.filter (fun j => x j = -1)) = _
  rw [h]

private theorem flip_neg {ι : Type} [DecidableEq ι] (x : Cube ι) (i : ι) :
    flipSign (-x) i = -(flipSign x i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipSign]
  · simp [flipSign, Function.update_of_ne h]

private theorem positive_flip_of_pos {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : Cube ι) (i : ι) (hi : x i = 1) :
    positive (flipSign x i) = (positive x).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [positive, flipSign, hi]
  · rw [Finset.mem_erase, mem_positive, mem_positive]
    change Function.update x i (-x i) j = 1 ↔ j ≠ i ∧ x j = 1
    rw [Function.update_of_ne h]
    exact ⟨fun eq => ⟨h, eq⟩, And.right⟩

private theorem positive_flip_of_neg {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : Cube ι) (i : ι) (hi : x i = -1) :
    positive (flipSign x i) = insert i (positive x) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [positive, flipSign, hi]
  · rw [Finset.mem_insert, mem_positive, mem_positive]
    change Function.update x i (-x i) j = 1 ↔ j = i ∨ x j = 1
    rw [Function.update_of_ne h]
    exact ⟨Or.inr, fun eq => eq.resolve_left h⟩

private theorem flip_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) (K : ι → ℝ)
    (hf : ∀ (S : Finset ι) i, |f (insert i S) - f S| ≤ K i)
    (x : Cube ι) (i : ι) :
    |imbalance f x - imbalance f (flipSign x i)| ≤ 2 * K i := by
  have h (y : Cube ι) : |f (positive (flipSign y i)) - f (positive y)| ≤ K i := by
    rcases Int.units_eq_one_or (y i) with hi | hi
    · rw [positive_flip_of_pos y i hi, abs_sub_comm]
      have hit : i ∈ positive y := by simp [positive, hi]
      simpa only [Finset.insert_erase hit] using hf ((positive y).erase i) i
    · rw [positive_flip_of_neg y i hi]
      exact hf _ _
  have hp : |f (positive x) - f (positive (flipSign x i))| ≤ K i := by
    rw [abs_sub_comm]
    exact h x
  have hn := h (-x)
  rw [flip_neg] at hn
  rw [imbalance_eq, imbalance_eq,
    show f (positive x) - f (positive (-x)) -
      (f (positive (flipSign x i)) - f (positive (-(flipSign x i)))) =
      (f (positive x) - f (positive (flipSign x i))) +
        (f (positive (-(flipSign x i))) - f (positive (-x))) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private theorem distance_bound {ι : Type} [DecidableEq ι] (g : Cube ι → ℝ) (K : ι → ℝ)
    (hK : ∀ i, 0 ≤ K i) (hstep : ∀ x i, |g x - g (flipSign x i)| ≤ K i)
    (D : Finset ι) (x y : Cube ι) (hagree : ∀ i ∉ D, x i = y i) :
    |g x - g y| ≤ ∑ i ∈ D, K i := by
  induction D using Finset.induction_on generalizing x with
  | empty =>
    have he : x = y := funext (fun i => hagree i (by simp))
    simp [he]
  | @insert j D hj ih =>
    let z := Function.update x j (y j)
    have hz : ∀ i ∉ D, z i = y i := by
      intro i hi
      by_cases hij : i = j
      · subst i
        simp [z]
      · rw [show z i = x i from Function.update_of_ne hij _ _]
        exact hagree i (by simp [hij, hi])
    have hs : |g x - g z| ≤ K j := by
      by_cases he : x j = y j
      · have : z = x := by
          dsimp [z]
          rw [← he, Function.update_eq_self]
        simpa [this] using hK j
      · simpa only [z, flipSign, neg_unit_of_ne he] using hstep x j
    rw [Finset.sum_insert hj]
    exact (abs_sub_le (g x) (g z) (g y)).trans (add_le_add hs (ih z hz))

private theorem sign_insert_distance {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (j : ι) : hammingDist (signVec (insert j S)) (signVec S) ≤ 1 := by
  unfold hammingDist
  apply le_trans (Finset.card_le_card (t := {j}) ?_) (by simp)
  intro k hk
  simp only [Finset.mem_singleton]
  by_contra h
  exact (Finset.mem_filter.mp hk).2 (by simp [signVec, h])

theorem solution :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ), IsOneLipschitz f →
      IsOdd (imbalance f) ∧ IsLip 2 (imbalance f) ∧
        ∀ x y : Cube ι, (∀ j ∈ relevant f, x j = y j) → imbalance f x = imbalance f y) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : Cube ι → ℝ), IsOdd g → IsLip 2 g →
      IsOneLipschitz (fun S => g (signVec S) / 2) ∧
        imbalance (fun S => g (signVec S) / 2) = g ∧
        relevant (fun S => g (signVec S) / 2) = relevantCoords g) ∧
    (∀ (V ι : Type) [Fintype ι] [DecidableEq ι] (F : V → Finset ι → ℝ) (c : ℝ),
      DiscLE F c ↔ ∃ x : Cube ι, ∀ v, |imbalance (F v) x| ≤ c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ _ f hf
    classical
    refine ⟨?_, ?_, ?_⟩
    · intro x
      simp only [imbalance_eq, neg_neg, neg_sub]
    · intro x y
      let D := Finset.univ.filter (fun j => x j ≠ y j)
      have h := distance_bound (imbalance f) (fun _ => 2) (by norm_num)
        (fun z j => by simpa using flip_bound f (fun _ => 1) hf z j) D x y
        (fun j hj => by simpa [D] using hj)
      change |imbalance f x - imbalance f y| ≤ 2 * (D.card : ℝ)
      rw [mul_comm]
      simpa only [Finset.sum_const, nsmul_eq_mul] using h
    · intro x y hxy
      let D := Finset.univ.filter (fun j => j ∉ relevant f)
      let K : ι → ℝ := fun j => if j ∈ relevant f then 1 else 0
      have hb : ∀ (S : Finset ι) j, |f (insert j S) - f S| ≤ K j := by
        intro S j
        by_cases h : j ∈ relevant f
        · simpa [K, h] using hf S j
        · have he : f S = f (insert j S) := by
            by_contra hne
            exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hne⟩)
          simp [← he, K, h]
      have h := distance_bound (imbalance f) (fun j => 2 * K j) (by
        intro j
        dsimp [K]
        split <;> norm_num) (flip_bound f K hb) D x y (fun j hj => by
        apply hxy
        simpa [D] using hj)
      have hz : ∑ j ∈ D, 2 * K j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [K, (Finset.mem_filter.mp hj).2]
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hz ▸ h) (abs_nonneg _)))
  · intro ι _ _ g ho hl
    let f : Finset ι → ℝ := fun S => g (signVec S) / 2
    refine ⟨?_, ?_, ?_⟩
    · intro S j
      have h := hl (signVec (insert j S)) (signVec S)
      have hd : (hammingDist (signVec (insert j S)) (signVec S) : ℝ) ≤ 1 := by
        exact_mod_cast sign_insert_distance S j
      change |g (signVec (insert j S)) / 2 - g (signVec S) / 2| ≤ 1
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · funext x
      change imbalance f x = g x
      rw [imbalance_eq]
      simp only [f, sign_positive, ho x]
      ring
    · classical
      change relevant f = relevantCoords g
      ext j
      simp only [relevant, relevantCoords, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨S, hS⟩
        have hj : j ∉ S := fun hj => hS (by rw [Finset.insert_eq_of_mem hj])
        have hs : signVec (insert j S) = flipSign (signVec S) j := by
          funext i
          by_cases h : i = j
          · subst i
            simp [flipSign, signVec, hj]
          · simp [flipSign, signVec, h]
        refine ⟨signVec S, ?_⟩
        intro he
        change g (signVec S) = g (flipSign (signVec S) j) at he
        exact hS (by simp only [f, hs, he])
      · rintro ⟨x, hx⟩
        change g x ≠ g (flipSign x j) at hx
        have hne : f (positive x) ≠ f (positive (flipSign x j)) := by
          intro he
          simp only [f, sign_positive] at he
          exact hx (by linarith)
        rcases Int.units_eq_one_or (x j) with hj | hj
        · have hm : j ∈ positive x := by simp [positive, hj]
          refine ⟨(positive x).erase j, ?_⟩
          rw [Finset.insert_erase hm, ← positive_flip_of_pos x j hj]
          exact hne.symm
        · exact ⟨positive x, positive_flip_of_neg x j hj ▸ hne⟩
  · intro V ι _ _ F c
    constructor
    · rintro ⟨S, hS⟩
      refine ⟨signVec S, fun v => ?_⟩
      simpa only [imbalance_eq, positive_neg, positive_sign] using hS v
    · rintro ⟨x, hx⟩
      refine ⟨positive x, fun v => ?_⟩
      simpa only [imbalance_eq, positive_neg] using hx v
