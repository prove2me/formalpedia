-- Prove2me | solution 1 for family162_necessary_order_for_ryser_construction
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T15:51:16.273505+00:00
-- url     : https://prove2.me/submissions/dcfe5856-ebe3-4cbc-9cfe-75b4fb2a4acb

import Mathlib


set_option autoImplicit false

namespace Family162

/-- Count unordered pairs of generator directions for the compatible slots. -/
theorem direction_floor (q : ℕ)
    (slots : Fin (2 * (q + 1)) → Finset (Fin (q + 1)))
    (hFour : ∀ i, (slots i).card = 4)
    (hShared : ∀ i j, i ≠ j → (slots i ∩ slots j).card ≤ 1) :
    24 ≤ q := by
  let pairs := fun i => (slots i).powersetCard 2
  have hdis :
      (↑(Finset.univ : Finset (Fin (2 * (q + 1)))) : Set _).PairwiseDisjoint pairs := by
    intro i _ j _ hij
    apply Finset.disjoint_left.2
    intro p hi hj
    obtain ⟨hsubi, hc⟩ := Finset.mem_powersetCard.1 hi
    obtain ⟨hsubj, _⟩ := Finset.mem_powersetCard.1 hj
    have hsub : p ⊆ slots i ∩ slots j := Finset.subset_inter hsubi hsubj
    have hn := (Finset.card_le_card hsub).trans (hShared i j hij)
    omega
  have hsub : Finset.univ.biUnion pairs ⊆ (Finset.univ : Finset (Fin (q + 1))).powersetCard 2 := by
    intro p hp
    obtain ⟨i, _, hp⟩ := Finset.mem_biUnion.1 hp
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_powersetCard.1 hp).2⟩
  have hpairs (i : Fin (2 * (q + 1))) : (pairs i).card = 6 := by
    simp [pairs, Finset.card_powersetCard, hFour, Nat.choose]
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis] at h
  simp only [hpairs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.card_powersetCard, Nat.choose_two_right, Nat.add_sub_cancel] at h
  have hmul : 24 * (q + 1) ≤ q * (q + 1) := by
    have ht : 12 * (q + 1) ≤ q * (q + 1) / 2 := by
      calc
        12 * (q + 1) = 2 * (q + 1) * 6 := by ring
        _ ≤ (q + 1) * q / 2 := h
        _ = q * (q + 1) / 2 := by rw [mul_comm q]
    calc
      24 * (q + 1) = 2 * (12 * (q + 1)) := by ring
      _ ≤ q * (q + 1) := by omega
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

end Family162


set_option autoImplicit false

namespace Family162
open scoped BigOperators

abbrev DeletedIndex (q : ℕ) := Fin (q + 1) × Fin 3

/-- Three deleted lines in each of the q+1 directions. -/
def deletedUnion {q : ℕ} (D : DeletedIndex q → Finset (Fin (q * q))) : Finset (Fin (q * q)) :=
  Finset.univ.biUnion D

/-- The complement of the union of the deleted lines in the affine point set. -/
def core {q : ℕ} (D : DeletedIndex q → Finset (Fin (q * q))) : Finset (Fin (q * q)) :=
  Finset.univ \ deletedUnion D

def multiplicity {P L : Type*} [DecidableEq P] [Fintype L]
    (D : L → Finset P) (p : P) : ℕ :=
  ∑ i, if p ∈ D i then 1 else 0

private theorem indicator_sum {P : Type*} [DecidableEq P]
    (U s : Finset P) (h : s ⊆ U) :
    (∑ p ∈ U, if p ∈ s then (1 : ℕ) else 0) = s.card := by
  rw [← Finset.sum_filter]
  have hf : U.filter (fun p => p ∈ s) = s := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hp => ⟨h hp, hp⟩⟩
  rw [hf]
  simp

private theorem first_moment {P L : Type*} [DecidableEq P] [Fintype L]
    (U : Finset P) (D : L → Finset P) (hU : ∀ i, D i ⊆ U) :
    (∑ p ∈ U, multiplicity D p) = ∑ i, (D i).card := by
  unfold multiplicity
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => indicator_sum U (D i) (hU i))

private theorem second_moment {P L : Type*} [DecidableEq P] [Fintype L]
    (U : Finset P) (D : L → Finset P) (hU : ∀ i, D i ⊆ U) :
    (∑ p ∈ U, multiplicity D p ^ 2) = ∑ i, ∑ j, (D i ∩ D j).card := by
  calc
    (∑ p ∈ U, multiplicity D p ^ 2) =
        ∑ p ∈ U, ∑ i, ∑ j, if p ∈ D i ∩ D j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [pow_two, multiplicity, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : p ∈ D i <;> by_cases hj : p ∈ D j <;> simp [hi, hj]
    _ = ∑ i, ∑ j, ∑ p ∈ U, if p ∈ D i ∩ D j then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, (D i ∩ D j).card := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact indicator_sum U (D i ∩ D j) (Finset.inter_subset_left.trans (hU i))

private theorem other_directions (q : ℕ) (i : DeletedIndex q) :
    (∑ j : DeletedIndex q, if j.1 ≠ i.1 then (1 : ℕ) else 0) = 3 * q := by
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter (fun j : DeletedIndex q => j.1 ≠ i.1)) =
      (Finset.univ.erase i.1) ×ˢ (Finset.univ : Finset (Fin 3)) := by
    ext j
    simp
  rw [hf]
  simp [Finset.card_erase_of_mem, Nat.mul_comm]

/-- Intersection counts recover the two moments used to bound the core. -/
theorem covered_lower (q : ℕ) (hq : 0 < q)
    (D : DeletedIndex q → Finset (Fin (q * q)))
    (hD : ∀ i j, (D i ∩ D j).card =
      if i = j then q else if i.1 = j.1 then 0 else 1) :
    3 * q * (q + 1) ≤ 4 * (deletedUnion D).card := by
  let U := deletedUnion D
  have sub : ∀ i, D i ⊆ U := fun i _ hm => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hm⟩
  have hline (i : DeletedIndex q) : (D i).card = q := by simpa using hD i i
  have hfirst : (∑ p ∈ U, multiplicity D p) = 3 * q * (q + 1) := by
    rw [first_moment U D sub]
    simp [hline, Fintype.card_prod]
    ring
  have hpair (i j : DeletedIndex q) : (D i ∩ D j).card =
      (if j = i then q else 0) + (if j.1 ≠ i.1 then 1 else 0) := by
    rw [hD]
    by_cases hij : j = i
    · subst j
      simp
    · have hji : i ≠ j := Ne.symm hij
      by_cases hh : j.1 = i.1
      · rw [if_neg hji, if_pos hh.symm, if_neg hij, if_neg (not_not_intro hh), zero_add]
      · rw [if_neg hji, if_neg (Ne.symm hh), if_neg hij, if_pos hh, zero_add]
  have hsecond : (∑ p ∈ U, multiplicity D p ^ 2) = 4 * (3 * q * (q + 1)) := by
    rw [second_moment U D sub]
    simp_rw [hpair, Finset.sum_add_distrib, other_directions]
    simp [Fintype.card_prod]
    ring
  have hc := sq_sum_le_card_mul_sum_sq (s := U) (f := multiplicity D)
  rw [hfirst, hsecond] at hc
  have hcancel : (3 * q * (q + 1)) * (3 * q * (q + 1)) ≤
      (4 * U.card) * (3 * q * (q + 1)) := by simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hc
  exact Nat.le_of_mul_le_mul_right hcancel (by positivity)

theorem core_upper (q : ℕ) (hq : 0 < q)
    (D : DeletedIndex q → Finset (Fin (q * q)))
    (hD : ∀ i j, (D i ∩ D j).card =
      if i = j then q else if i.1 = j.1 then 0 else 1) :
    ((core D).card : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 3) / 4 := by
  have hcovered := covered_lower q hq D hD
  have hcovered' : 3 * (q : ℝ) * ((q : ℝ) + 1) ≤ 4 * ((deletedUnion D).card : ℝ) := by
    exact_mod_cast hcovered
  have hc : (core D).card + (deletedUnion D).card = q * q := by
    rw [core, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hs := Finset.card_le_card (Finset.subset_univ (deletedUnion D))
    simpa using Nat.sub_add_cancel hs
  have hc' : ((core D).card : ℝ) + ((deletedUnion D).card : ℝ) = (q : ℝ) * q := by
    exact_mod_cast hc
  nlinarith only [hcovered', hc']

/-- The arithmetic conclusion from the parallel cover count and the occupancy cap. -/
theorem arithmetic_floor (q : ℕ) (ρ : ℝ) (hρ : ρ ≤ 1 / 4)
    (hConc : (1 - ρ / 4) * (q : ℝ) ≤ (q : ℝ) - 3) :
    48 ≤ q ∧ (Nat.Prime q → 53 ≤ q) := by
  have hρq : ρ * (q : ℝ) ≤ (q : ℝ) / 4 := by
    linarith [mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (α := ℝ) q)]
  have hlo : 12 ≤ ρ * (q : ℝ) := by nlinarith only [hConc]
  have h48 : (48 : ℝ) ≤ q := by linarith
  have h48n : 48 ≤ q := by exact_mod_cast h48
  refine ⟨h48n, fun hp => ?_⟩
  by_contra! h
  interval_cases q <;> exact (by decide : ¬ Nat.Prime _) hp

/-- The paper's occupancy and concentration conditions imply the order floor.
The input C lists the q−3 remaining parallel lines of one direction. -/
theorem order_floor (q : ℕ) (hq : 4 ≤ q)
    (D : DeletedIndex q → Finset (Fin (q * q)))
    (hD : ∀ i j, (D i ∩ D j).card =
      if i = j then q else if i.1 = j.1 then 0 else 1)
    (C : Fin (q - 3) → Finset (Fin (q * q)))
    (hdisjoint : Pairwise fun i j => Disjoint (C i) (C j))
    (g : Fin (q + 1))
    (hpencil : ∀ p, (∃ i : Fin 3, p ∈ D (g, i)) ∨ p ∈ Finset.univ.biUnion C)
    (ρ : ℝ)
    (hOcc : ∀ i, ρ * (q : ℝ) ≤ ((C i ∩ core D).card : ℝ))
    (hConc : core D ⊆ Finset.univ.biUnion C →
      (1 - ρ / 4) * (q : ℝ) ≤ ((q - 3 : ℕ) : ℝ)) :
    ρ ≤ 1 / 4 ∧ 48 ≤ q ∧ (Nat.Prime q → 53 ≤ q) := by
  have hcover : core D ⊆ Finset.univ.biUnion C := by
    intro p hp
    apply (hpencil p).resolve_left
    rintro ⟨i, hi⟩
    have hn : p ∉ deletedUnion D := (Finset.mem_sdiff.1 hp).2
    exact hn (Finset.mem_biUnion.2 ⟨(g, i), Finset.mem_univ _, hi⟩)
  let F := fun i => C i ∩ core D
  have hF : Finset.univ.biUnion F ⊆ core D := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hp
    exact (Finset.mem_inter.1 hi).2
  have hdis : (↑(Finset.univ : Finset (Fin (q - 3))) : Set _).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact (hdisjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hcard : (∑ i, (F i).card) ≤ (core D).card := by
    rw [← Finset.card_biUnion hdis]
    exact Finset.card_le_card hF
  have hcard' : (∑ i, ((F i).card : ℝ)) ≤ ((core D).card : ℝ) := by exact_mod_cast hcard
  have hsum : ((q - 3 : ℕ) : ℝ) * (ρ * (q : ℝ)) ≤ ((core D).card : ℝ) := by
    have hs : (∑ _ : Fin (q - 3), ρ * (q : ℝ)) ≤ ∑ i, ((F i).card : ℝ) :=
      Finset.sum_le_sum (fun i _ => hOcc i)
    simpa using hs.trans hcard'
  have hq3 : 3 ≤ q := by omega
  have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < q := by linarith
  have hsub : (0 : ℝ) < (q : ℝ) - 3 := by linarith
  rw [Nat.cast_sub hq3, Nat.cast_ofNat] at hsum
  have hu := core_upper q (by omega) D hD
  have hmul : ((q : ℝ) - 3) * (ρ * q) ≤ ((q : ℝ) - 3) * ((q : ℝ) / 4) :=
    hsum.trans (hu.trans_eq (by ring))
  have hρq : ρ * (q : ℝ) ≤ (q : ℝ) / 4 := le_of_mul_le_mul_left hmul hsub
  have hρ : ρ ≤ (1 : ℝ) / 4 :=
    le_of_mul_le_mul_right (show ρ * (q : ℝ) ≤ (1 / 4 : ℝ) * q by linarith) hpos
  have hConc' := hConc hcover
  rw [Nat.cast_sub hq3, Nat.cast_ofNat] at hConc'
  exact ⟨hρ, arithmetic_floor q ρ hρ hConc'⟩

end Family162

theorem solution :
    (∀ (q : ℕ) (slots : Fin (2 * (q + 1)) → Finset (Fin (q + 1))),
      (∀ i, (slots i).card = 4) →
      (∀ i j, i ≠ j → (slots i ∩ slots j).card ≤ 1) →
      24 ≤ q) ∧
    (∀ (q : ℕ), 4 ≤ q →
      ∀ (D : Fin (q + 1) × Fin 3 → Finset (Fin (q * q))),
        let R := Finset.univ \ Finset.univ.biUnion D
        (∀ i j, (D i ∩ D j).card =
          if i = j then q else if i.1 = j.1 then 0 else 1) →
        ∀ (C : Fin (q - 3) → Finset (Fin (q * q))),
          (Pairwise fun i j => Disjoint (C i) (C j)) →
          ∀ (g : Fin (q + 1)),
            (∀ p, (∃ i : Fin 3, p ∈ D (g, i)) ∨ p ∈ Finset.univ.biUnion C) →
            ∀ (ρ : ℝ),
              (∀ i, ρ * (q : ℝ) ≤ ((C i ∩ R).card : ℝ)) →
              (R ⊆ Finset.univ.biUnion C → (1 - ρ / 4) * (q : ℝ) ≤ ((q - 3 : ℕ) : ℝ)) →
              ρ ≤ 1 / 4 ∧ 48 ≤ q ∧ (Nat.Prime q → 53 ≤ q)) := by
  exact ⟨Family162.direction_floor, Family162.order_floor⟩
