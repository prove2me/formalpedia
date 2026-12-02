-- Prove2me | solution 1 for P06GroupedStar.one_block_shortcut_exact_degree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T13:33:11.385255+00:00
-- url     : https://prove2.me/submissions/0db7448d-4076-4b11-8e1c-a6d1fd55611d

import Definitions.hex_f9.hex_ea.Def_GroupedStarNonemptyShortcut
import Definitions.hex_c9.hex_95.Def_T69P06GroupedStar
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Multiset

-- Source module: ShortcutLibrary
-- Source module: GroupedSupport
namespace P06GroupedStar
noncomputable section

/-- The position cyclically following a block end. -/
def blockNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨if i.val + 1 < m then i.val + 1 else 0, by split_ifs <;> omega⟩

/-- The cyclic predecessor of a block start. -/
def blockPrev {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨if i.val = 0 then m - 1 else i.val - 1, by split_ifs <;> omega⟩

theorem blockPrev_next {m : ℕ} (hm : 0 < m) (i : Fin m) :
    blockPrev hm (blockNext hm i) = i := by
  apply Fin.ext
  have hi : i.val < m := i.isLt
  by_cases h : i.val + 1 < m
  · simp [blockPrev, blockNext, h]
  · have hlast : i.val = m - 1 := by omega
    have hlastnot : ¬ m - 1 + 1 < m := by omega
    simp [blockPrev, blockNext, h, hlast, hlastnot]

theorem blockNext_prev {m : ℕ} (hm : 0 < m) (i : Fin m) :
    blockNext hm (blockPrev hm i) = i := by
  apply Fin.ext
  simp only [blockPrev, blockNext]
  have hi : i.val < m := i.isLt
  split_ifs <;> omega

theorem blockNext_bijective {m : ℕ} (hm : 0 < m) :
    Function.Bijective (blockNext hm) := by
  constructor
  · intro i j h
    have h' := congrArg (blockPrev hm) h
    simpa only [blockPrev_next] using h'
  · intro i
    exact ⟨blockPrev hm i, blockNext_prev hm i⟩

/-- Each block end maps to the following start, with the final end wrapping to
position zero; this handles arbitrary nonuniform contiguous block lengths. -/
theorem blockEnds_card_eq_starts {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) :
    (blockEnds m blockStart).card = (blockStarts m blockStart).card := by
  apply Finset.card_bijective (blockNext hm) (blockNext_bijective hm)
  intro i
  simp only [blockEnds, blockStarts, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold blockNext
  split_ifs with h
  · simp [h]
  · simp [h, hfirst]

/-- Every valid partition has at least one block and at most m blocks. -/
theorem blockCount_pos_le {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) :
    0 < blockCount m blockStart ∧ blockCount m blockStart ≤ m := by
  constructor
  · apply Finset.card_pos.mpr
    exact ⟨⟨0, hm⟩, by simp [blockStarts, hfirst]⟩
  · exact (Finset.card_le_univ (blockStarts m blockStart)).trans (by simp)

end
end P06GroupedStar

-- Source module: GroupedRank
namespace P06GroupedStar
noncomputable section

/-- The block starts at or before a position. -/
def startsThrough {m : ℕ} (blockStart : Fin m → Bool) (i : Fin m) : Finset (Fin m) :=
  (blockStarts m blockStart).filter fun j => j.val ≤ i.val

theorem startsThrough_nonempty {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) (i : Fin m) :
    (startsThrough blockStart i).Nonempty := by
  refine ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst⟩
  · exact Nat.zero_le _

theorem startsThrough_subset {m : ℕ} (blockStart : Fin m → Bool) (i : Fin m) :
    startsThrough blockStart i ⊆ blockStarts m blockStart := Finset.filter_subset _ _

/-- Zero-based block index, valid because the first position starts a block. -/
def positionBlock {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) (i : Fin m) :
    Fin (blockCount m blockStart) :=
  ⟨(startsThrough blockStart i).card - 1, by
    have hp : 0 < (startsThrough blockStart i).card :=
      Finset.card_pos.mpr (startsThrough_nonempty blockStart hm hfirst i)
    have hle := Finset.card_le_card (startsThrough_subset blockStart i)
    dsimp [blockCount]
    omega⟩

/-- Between two positions with no new start, their block ranks agree. -/
theorem startsThrough_same_without_start {m : ℕ} (blockStart : Fin m → Bool)
    (i : Fin m) (hi : 0 < i.val) (hnot : blockStart i = false) :
    startsThrough blockStart i = startsThrough blockStart ⟨i.val - 1, by omega⟩ := by
  ext j
  simp only [startsThrough, blockStarts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hj, hle⟩
    have hne : j.val ≠ i.val := by
      intro heq
      have heq' : j = i := Fin.ext heq
      subst j
      simp [hnot] at hj
    exact ⟨hj, by omega⟩
  · rintro ⟨hj, hle⟩
    exact ⟨hj, by omega⟩

theorem positionBlock_same_without_start {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (i : Fin m) (hi : 0 < i.val) (hnot : blockStart i = false) :
    positionBlock blockStart hm hfirst i =
      positionBlock blockStart hm hfirst ⟨i.val - 1, by omega⟩ := by
  apply Fin.ext
  change (startsThrough blockStart i).card - 1 =
    (startsThrough blockStart ⟨i.val - 1, by omega⟩).card - 1
  rw [startsThrough_same_without_start blockStart i hi hnot]

/-- A later start strictly increases the count of starts seen so far. -/
theorem startsThrough_card_strict {m : ℕ} (blockStart : Fin m → Bool)
    (i j : Fin m) (hj : blockStart j = true) (hlt : i.val < j.val) :
    (startsThrough blockStart i).card < (startsThrough blockStart j).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    simp only [startsThrough, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩
  · intro heq
    have hjmem : j ∈ startsThrough blockStart j := by
      simp [startsThrough, blockStarts, hj]
    have hjnot : j ∉ startsThrough blockStart i := by
      intro hmem
      have hle : j.val ≤ i.val := (Finset.mem_filter.mp hmem).2
      omega
    rw [← heq] at hjmem
    exact hjnot hjmem

/-- Distinct block starts have distinct zero-based block indices. -/
theorem positionBlock_injOn_starts {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) :
    Set.InjOn (positionBlock blockStart hm hfirst) (blockStarts m blockStart) := by
  intro i hi j hj heq
  have hi' : blockStart i = true := (Finset.mem_filter.mp hi).2
  have hj' : blockStart j = true := (Finset.mem_filter.mp hj).2
  by_contra hne
  have hval : i.val ≠ j.val := by
    intro hv
    exact hne (Fin.ext hv)
  have hposi : 0 < (startsThrough blockStart i).card :=
    Finset.card_pos.mpr (startsThrough_nonempty blockStart hm hfirst i)
  have hposj : 0 < (startsThrough blockStart j).card :=
    Finset.card_pos.mpr (startsThrough_nonempty blockStart hm hfirst j)
  have hrank := congrArg Fin.val heq
  change (startsThrough blockStart i).card - 1 =
    (startsThrough blockStart j).card - 1 at hrank
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hc := startsThrough_card_strict blockStart i j hj' hlt
    omega
  · have hc := startsThrough_card_strict blockStart j i hi' hgt
    omega

/-- Every block index is represented by its unique block start. -/
theorem positionBlock_surjective_on_starts {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (b : Fin (blockCount m blockStart)) :
    ∃ i : Fin m, blockStart i = true ∧ positionBlock blockStart hm hfirst i = b := by
  have hcard :
      ((blockStarts m blockStart).image (positionBlock blockStart hm hfirst)).card =
        Fintype.card (Fin (blockCount m blockStart)) := by
    rw [Finset.card_image_of_injOn (positionBlock_injOn_starts blockStart hm hfirst)]
    exact (Fintype.card_fin _).symm
  have himage := Finset.eq_univ_of_card _ hcard
  have hb : b ∈ (blockStarts m blockStart).image (positionBlock blockStart hm hfirst) := by
    rw [himage]
    exact Finset.mem_univ _
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hb
  exact ⟨i, (Finset.mem_filter.mp hi).2, heq⟩

/-- Between distinct block ends, a new block start is encountered. -/
theorem startsThrough_card_strict_of_ends {m : ℕ} (blockStart : Fin m → Bool)
    (i j : Fin m) (hi : i ∈ blockEnds m blockStart) (hlt : i.val < j.val) :
    (startsThrough blockStart i).card < (startsThrough blockStart j).card := by
  have hnext : i.val + 1 < m := by have hj := j.isLt; omega
  let next : Fin m := ⟨i.val + 1, hnext⟩
  have hstart : blockStart next = true := by
    have he := (Finset.mem_filter.mp hi).2
    simpa [blockEnds, next, hnext] using he
  have hltNext : i.val < next.val := by simp [next]
  have hstrict := startsThrough_card_strict blockStart i next hstart hltNext
  have hsub : startsThrough blockStart next ⊆ startsThrough blockStart j := by
    intro x hx
    simp only [startsThrough, Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hn : next.val ≤ j.val := by simp [next]; omega
    omega
  exact lt_of_lt_of_le hstrict (Finset.card_le_card hsub)

/-- Different block ends also have distinct block indices. -/
theorem positionBlock_injOn_ends {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) :
    Set.InjOn (positionBlock blockStart hm hfirst) (blockEnds m blockStart) := by
  intro i hi j hj heq
  by_contra hne
  have hval : i.val ≠ j.val := by
    intro hv
    exact hne (Fin.ext hv)
  have hposi : 0 < (startsThrough blockStart i).card :=
    Finset.card_pos.mpr (startsThrough_nonempty blockStart hm hfirst i)
  have hposj : 0 < (startsThrough blockStart j).card :=
    Finset.card_pos.mpr (startsThrough_nonempty blockStart hm hfirst j)
  have hrank := congrArg Fin.val heq
  change (startsThrough blockStart i).card - 1 =
    (startsThrough blockStart j).card - 1 at hrank
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hc := startsThrough_card_strict_of_ends blockStart i j hi hlt
    omega
  · have hc := startsThrough_card_strict_of_ends blockStart j i hj hgt
    omega

/-- Every block index is also represented by a block end. -/
theorem positionBlock_surjective_on_ends {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (b : Fin (blockCount m blockStart)) :
    ∃ i : Fin m, i ∈ blockEnds m blockStart ∧
      positionBlock blockStart hm hfirst i = b := by
  have hcard :
      ((blockEnds m blockStart).image (positionBlock blockStart hm hfirst)).card =
        Fintype.card (Fin (blockCount m blockStart)) := by
    rw [Finset.card_image_of_injOn (positionBlock_injOn_ends blockStart hm hfirst)]
    rw [blockEnds_card_eq_starts blockStart hm hfirst]
    exact (Fintype.card_fin _).symm
  have himage := Finset.eq_univ_of_card _ hcard
  have hb : b ∈ (blockEnds m blockStart).image (positionBlock blockStart hm hfirst) := by
    rw [himage]
    exact Finset.mem_univ _
  exact Finset.mem_image.mp hb

end
end P06GroupedStar

-- Source module: GroupedCubeParity
namespace P06GroupedStar

open MvPolynomial

/-- A monomial of total degree below the number of coordinates omits one. -/
theorem groupedCube_monomial_missing {k : ℕ} (P : Poly k)
    (e : Fin k →₀ ℕ) (he : e ∈ P.support) (hd : P.totalDegree < k) :
    ∃ i : Fin k, e i = 0 := by
  classical
  by_contra h
  push_neg at h
  have hsum : k ≤ ∑ i : Fin k, e i := by
    calc
      k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, e i := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.one_le_iff_ne_zero.mpr (h i)
  have htotal : e.sum (fun _ a => a) ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree he
  have heq : (∑ i : Fin k, e i) = e.sum (fun _ a => a) := by
    symm
    exact Finsupp.sum_fintype e (fun _ a => a) (by intro _; rfl)
  omega

/-- Summing a monomial over a Boolean cube cancels in an unused coordinate. -/
theorem groupedCube_monomial_sum_zero {k : ℕ} (i : Fin k)
    (e : Fin k →₀ ℕ) (c : F2) (hi : e i = 0) :
    (∑ y : Fin k → F2,
      MvPolynomial.eval₂ (RingHom.id F2) y (MvPolynomial.monomial e c)) = 0 := by
  classical
  let flip (y : Fin k → F2) := Function.update y i (y i + 1)
  have hinvol (y : Fin k → F2) : flip (flip y) = y := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [flip]
      calc
        (y i + 1) + 1 = y i + (1 + 1) := by ac_rfl
        _ = y i := by rw [ZModModule.add_self 1]; simp
    · simp [flip, hji]
  have hne (y : Fin k → F2) : flip y ≠ y := by
    intro h
    have hv := congrArg (fun f : Fin k → F2 => f i) h
    have hone : (1 : F2) = 0 := by
      have hv' : y i + 1 = y i + 0 := by simpa [flip] using hv
      exact add_left_cancel hv'
    exact one_ne_zero hone
  have hmon (y : Fin k → F2) :
      MvPolynomial.eval₂ (RingHom.id F2) (flip y) (MvPolynomial.monomial e c) =
      MvPolynomial.eval₂ (RingHom.id F2) y (MvPolynomial.monomial e c) := by
    rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
    congr 1
    apply Finsupp.prod_congr
    intro v hv
    by_cases hvi : v = i
    · subst v
      have hne' := Finsupp.mem_support_iff.mp hv
      rw [hi] at hne'
      exact (hne' rfl).elim
    · simp [flip, hvi]
  apply Finset.sum_ninvolution (g := flip)
  · intro y
    rw [hmon]
    exact ZModModule.add_self _
  · intro y _ hnot
    exact hne y hnot
  · intro y
    exact Finset.mem_univ _
  · intro y
    exact hinvol y

/-- A polynomial of degree below the dimension has zero Boolean-cube sum. -/
theorem cube_sum_zero_of_totalDegree_lt {k : ℕ} (P : Poly k)
    (hdeg : P.totalDegree < k) :
    (∑ y : Fin k → F2, MvPolynomial.eval₂ (RingHom.id F2) y P) = 0 := by
  classical
  rw [MvPolynomial.as_sum P]
  simp only [MvPolynomial.eval₂_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨i, hi⟩ := groupedCube_monomial_missing P e he hdeg
  exact groupedCube_monomial_sum_zero i e (MvPolynomial.coeff e P) hi

/-- The indicator of all cube points except the all-one point has sum one. -/
theorem cube_sum_except_one (k : ℕ) (hk : 1 ≤ k) :
    (∑ y : Fin k → F2, if ∀ i, y i = 1 then (0 : F2) else 1) = 1 := by
  classical
  have hone (y : Fin k → F2) : (∀ i, y i = 1) ↔ y = 1 := by
    constructor
    · intro hy
      funext i
      exact hy i
    · intro hy i
      rw [hy]
      simp
  have hcardNat :
      (Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card =
        ∑ y : Fin k → F2, if y ≠ 1 then 1 else 0 := by
    simpa using (Finset.card_filter (fun y : Fin k → F2 => y ≠ 1) Finset.univ)
  have hcard :
      (∑ y : Fin k → F2, if y ≠ 1 then (1 : F2) else 0) =
        ((Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card : F2) := by
    rw [hcardNat, Nat.cast_sum]
    simp
  have hcount :
      (Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card = 2 ^ k - 1 := by
    rw [Finset.filter_ne' Finset.univ 1]
    simp [Fintype.card_fun, F2]
  have hcast : ((2 ^ k - 1 : ℕ) : F2) = 1 := by
    have hle : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.natCast_self]
    simp [show k ≠ 0 by omega, ZModModule.neg_eq_self]
  have hsum :
      (∑ y : Fin k → F2, if ∀ i, y i = 1 then (0 : F2) else 1) =
        ∑ y : Fin k → F2, if y ≠ 1 then (1 : F2) else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y = 1
    · simp [hy]
    · have hnot : ¬∀ i, y i = 1 := fun hall => hy ((hone y).mp hall)
      simp [hy, hnot]
  calc
    _ = ∑ y : Fin k → F2, if y ≠ 1 then (1 : F2) else 0 := hsum
    _ = ((Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card : F2) := hcard
    _ = ((2 ^ k - 1 : ℕ) : F2) := by rw [hcount]
    _ = 1 := hcast

end P06GroupedStar

-- Source module: GroupedGenericAlgebra
namespace P06GroupedStar
noncomputable section

/-- The two falsifying rows of a first-prefix gate add to its multilinear defect. -/
theorem firstPrefixIndicatorSum {n : ℕ} (y p : Poly n) :
    (1 + y) * (1 + p) + y * p = 1 + y + p := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  ring_nf
  rw [h2]
  simp

/-- The four falsifying rows of a continuing-prefix gate add to its defect. -/
theorem laterPrefixIndicatorSum {n : ℕ} (a y p : Poly n) :
    (1 + a) * (1 + y) * p + (1 + a) * y * p +
      a * (1 + y) * (1 + p) + a * y * p = p + a * (1 + y) := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  have h4 : (4 : Poly n) = 0 := by
    calc
      (4 : Poly n) = 2 + 2 := by norm_num
      _ = 0 := by rw [h2]; simp
  ring_nf
  rw [h2, h4]
  simp

/-- The first branch and its truth-table defect derive the first block prefix. -/
theorem firstPrefixStep {n : ℕ} (x y p : Poly n) :
    x * (1 + p) = x * y + x * (1 + y + p) := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  ring_nf
  rw [h2]
  simp

/-- A branch and a local prefix defect extend the derivation to the next position. -/
theorem laterPrefixStep {n : ℕ} (x a y p : Poly n) :
    x * (1 + p) =
      x * (1 + a) + a * (x * y) + x * (p + a * (1 + y)) := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  ring_nf
  rw [h2]
  simp

/-- Every listed truth-table clause is an original IPS generator. -/
theorem prefixClause_mem_generators (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (p : Poly (2*m+1)) (hp : p ∈ prefixBad m blockStart i) :
    p ∈ originalGenerators m blockStart := by
  have hflat : p ∈ Finset.univ.toList.flatMap (prefixBad m blockStart) :=
    List.mem_flatMap.mpr ⟨i, by simp, hp⟩
  simp only [originalGenerators, List.mem_append]
  tauto

/-- An original generator has an actual placeholder in the joint polynomial. -/
theorem generator_has_placeholder (m : ℕ) (blockStart : Fin m → Bool)
    (p : Poly (2*m+1)) (hp : p ∈ originalGenerators m blockStart) :
    ∃ j : Fin (originalGenerators m blockStart).length,
      (originalGenerators m blockStart).getD j.val 0 = p := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp
  refine ⟨⟨i, hi⟩, ?_⟩
  simpa [List.getD, List.getElem?_eq_getElem hi] using heq

/-- Pick an actual source placeholder for a listed generator. -/
def generatorPlaceholder (m : ℕ) (blockStart : Fin m → Bool)
    (p : Poly (2*m+1)) (hp : p ∈ originalGenerators m blockStart) :
    JointPoly m blockStart :=
  MvPolynomial.X (Sum.inr (Classical.choose (generator_has_placeholder m blockStart p hp)))

theorem generatorPlaceholder_zero (m : ℕ) (blockStart : Fin m → Bool)
    (p : Poly (2*m+1)) (hp : p ∈ originalGenerators m blockStart) :
    MvPolynomial.aeval (zeroPlaceholders m blockStart)
      (generatorPlaceholder m blockStart p hp) = 0 := by
  exact MvPolynomial.aeval_X (R := F2) (zeroPlaceholders m blockStart)
    (Sum.inr (Classical.choose (generator_has_placeholder m blockStart p hp)))

theorem generatorPlaceholder_actual (m : ℕ) (blockStart : Fin m → Bool)
    (p : Poly (2*m+1)) (hp : p ∈ originalGenerators m blockStart) :
    MvPolynomial.aeval (substituteGenerators m blockStart)
      (generatorPlaceholder m blockStart p hp) = p := by
  calc
    _ = (originalGenerators m blockStart).getD
        (Classical.choose (generator_has_placeholder m blockStart p hp)).val 0 :=
      MvPolynomial.aeval_X (R := F2) (substituteGenerators m blockStart)
        (Sum.inr (Classical.choose (generator_has_placeholder m blockStart p hp)))
    _ = p := Classical.choose_spec (generator_has_placeholder m blockStart p hp)

theorem generatorPlaceholder_degree (m : ℕ) (blockStart : Fin m → Bool)
    (p : Poly (2*m+1)) (hp : p ∈ originalGenerators m blockStart) :
    (generatorPlaceholder m blockStart p hp).totalDegree ≤ 1 := by
  unfold generatorPlaceholder
  exact (MvPolynomial.totalDegree_X _).le

/-- The two false rows for a start prefix really occur in the original system. -/
theorem firstPrefixClauses_present (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : i.val = 0 ∨ blockStart i = true) :
    (1 + X (yVar m i)) * (1 + X (pVar m i)) ∈ prefixBad m blockStart i ∧
      X (yVar m i) * X (pVar m i) ∈ prefixBad m blockStart i := by
  constructor
  · simp only [prefixBad, dif_pos hi, firstPrefixBad, List.mem_map]
    refine ⟨fun _ => false, ?_, ?_⟩
    · simp
    · simp [pointIndicator, falseAt, Fin.prod_univ_two]
  · simp only [prefixBad, dif_pos hi, firstPrefixBad, List.mem_map]
    refine ⟨fun _ => true, ?_, ?_⟩
    · simp
    · simp [pointIndicator, falseAt, Fin.prod_univ_two]

/-- The first-prefix defect has a degree-one, zero-preserving source certificate. -/
theorem firstPrefixDefect_certificate (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : i.val = 0 ∨ blockStart i = true) :
    ∃ C : JointPoly m blockStart, C.totalDegree ≤ 1 ∧
      MvPolynomial.aeval (zeroPlaceholders m blockStart) C = 0 ∧
      MvPolynomial.aeval (substituteGenerators m blockStart) C =
        1 + X (yVar m i) + X (pVar m i) := by
  let a := (1 + X (yVar m i)) * (1 + X (pVar m i))
  let b := X (yVar m i) * X (pVar m i)
  have ha : a ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i a
      (firstPrefixClauses_present m blockStart i hi).1
  have hb : b ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i b
      (firstPrefixClauses_present m blockStart i hi).2
  let A := generatorPlaceholder m blockStart a ha
  let B := generatorPlaceholder m blockStart b hb
  refine ⟨A + B, ?_, ?_, ?_⟩
  · calc
      _ ≤ max A.totalDegree B.totalDegree := MvPolynomial.totalDegree_add A B
      _ ≤ 1 := max_le
        (generatorPlaceholder_degree m blockStart a ha)
        (generatorPlaceholder_degree m blockStart b hb)
  · rw [map_add]
    change MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart a ha) +
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart b hb) = 0
    rw [generatorPlaceholder_zero, generatorPlaceholder_zero, add_zero]
  · rw [map_add]
    change MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart a ha) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart b hb) =
      1 + X (yVar m i) + X (pVar m i)
    rw [generatorPlaceholder_actual, generatorPlaceholder_actual]
    exact firstPrefixIndicatorSum _ _

/-- Each of the four false continuing-prefix rows is an original clause. -/
theorem laterPrefixClauses_present (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : ¬ (i.val = 0 ∨ blockStart i = true)) :
    let prev := X (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)
    let y := X (yVar m i)
    let p := X (pVar m i)
    (1 + prev) * (1 + y) * p ∈ prefixBad m blockStart i ∧
    (1 + prev) * y * p ∈ prefixBad m blockStart i ∧
    prev * (1 + y) * (1 + p) ∈ prefixBad m blockStart i ∧
    prev * y * p ∈ prefixBad m blockStart i := by
  dsimp only
  simp only [prefixBad, dif_neg hi, laterPrefixBad, List.mem_map]
  constructor
  · refine ⟨fun j => decide (j.val = 2), ?_, ?_⟩
    · simp [prefixOK]
    · simp [pointIndicator, falseAt, Fin.prod_univ_three]
  constructor
  · refine ⟨fun j => decide (j.val ≠ 0), ?_, ?_⟩
    · simp [prefixOK]
    · simp [pointIndicator, falseAt, Fin.prod_univ_three]
  constructor
  · refine ⟨fun j => decide (j.val = 0), ?_, ?_⟩
    · simp [prefixOK]
    · simp [pointIndicator, falseAt, Fin.prod_univ_three]
  · refine ⟨fun _ => true, ?_, ?_⟩
    · simp [prefixOK]
    · simp [pointIndicator, falseAt, Fin.prod_univ_three]

/-- Every continuation defect also has a degree-one source certificate. -/
theorem laterPrefixDefect_certificate (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : ¬ (i.val = 0 ∨ blockStart i = true)) :
    ∃ C : JointPoly m blockStart, C.totalDegree ≤ 1 ∧
      MvPolynomial.aeval (zeroPlaceholders m blockStart) C = 0 ∧
      MvPolynomial.aeval (substituteGenerators m blockStart) C =
        X (pVar m i) +
          X (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩) * (1 + X (yVar m i)) := by
  let prev := X (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)
  let y := X (yVar m i)
  let p := X (pVar m i)
  let a := (1 + prev) * (1 + y) * p
  let b := (1 + prev) * y * p
  let c := prev * (1 + y) * (1 + p)
  let d := prev * y * p
  have hc := laterPrefixClauses_present m blockStart i hi
  have ha : a ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i a hc.1
  have hb : b ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i b hc.2.1
  have hcc : c ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i c hc.2.2.1
  have hd : d ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i d hc.2.2.2
  let A := generatorPlaceholder m blockStart a ha
  let B := generatorPlaceholder m blockStart b hb
  let C := generatorPlaceholder m blockStart c hcc
  let D := generatorPlaceholder m blockStart d hd
  have hA : A.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart a ha
  have hB : B.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart b hb
  have hC : C.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart c hcc
  have hD : D.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart d hd
  have hAB : (A+B).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add A B).trans (max_le hA hB)
  have hABC : (A+B+C).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add (A+B) C).trans (max_le hAB hC)
  refine ⟨A+B+C+D, (MvPolynomial.totalDegree_add (A+B+C) D).trans (max_le hABC hD), ?_, ?_⟩
  · rw [map_add, map_add, map_add]
    change MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart a ha) +
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart b hb) +
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart c hcc) +
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart d hd) = 0
    rw [generatorPlaceholder_zero, generatorPlaceholder_zero,
      generatorPlaceholder_zero, generatorPlaceholder_zero]
    simp
  · rw [map_add, map_add, map_add]
    change MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart a ha) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart b hb) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart c hcc) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart d hd) = p + prev * (1+y)
    rw [generatorPlaceholder_actual, generatorPlaceholder_actual,
      generatorPlaceholder_actual, generatorPlaceholder_actual]
    exact laterPrefixIndicatorSum prev y p

/-- Original x/y/p variables remain unchanged under both IPS substitutions. -/
def jointSourceVariable (m : ℕ) (blockStart : Fin m → Bool)
    (v : Fin (2*m+1)) : JointPoly m blockStart := MvPolynomial.X (Sum.inl v)

theorem jointSourceVariable_zero (m : ℕ) (blockStart : Fin m → Bool)
    (v : Fin (2*m+1)) :
    MvPolynomial.aeval (zeroPlaceholders m blockStart)
      (jointSourceVariable m blockStart v) = X v :=
  MvPolynomial.aeval_X (R := F2) (zeroPlaceholders m blockStart) (Sum.inl v)

theorem jointSourceVariable_actual (m : ℕ) (blockStart : Fin m → Bool)
    (v : Fin (2*m+1)) :
    MvPolynomial.aeval (substituteGenerators m blockStart)
      (jointSourceVariable m blockStart v) = X v :=
  MvPolynomial.aeval_X (R := F2) (substituteGenerators m blockStart) (Sum.inl v)

theorem jointSourceVariable_degree (m : ℕ) (blockStart : Fin m → Bool)
    (v : Fin (2*m+1)) : (jointSourceVariable m blockStart v).totalDegree ≤ 1 := by
  exact (MvPolynomial.totalDegree_X _).le

theorem branch_mem_generators (m : ℕ) (blockStart : Fin m → Bool) (i : Fin m) :
    X (xVar m) * X (yVar m i) ∈ originalGenerators m blockStart := by
  have hbranch : X (xVar m) * X (yVar m i) ∈
      Finset.univ.toList.map (fun j : Fin m => X (xVar m) * X (yVar m j)) :=
    List.mem_map.mpr ⟨i, by simp, rfl⟩
  simp only [originalGenerators, List.mem_append]
  tauto

/-- Degree-two derivation of x times the failure of a block prefix. -/
def HasBlockPrefixCertificate (m : ℕ) (blockStart : Fin m → Bool) (i : Fin m) : Prop :=
  ∃ C : JointPoly m blockStart, C.totalDegree ≤ 2 ∧
    MvPolynomial.aeval (zeroPlaceholders m blockStart) C = 0 ∧
    MvPolynomial.aeval (substituteGenerators m blockStart) C =
      X (xVar m) * (1 + X (pVar m i))

theorem blockPrefixCertificate_start (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : i.val = 0 ∨ blockStart i = true) :
    HasBlockPrefixCertificate m blockStart i := by
  obtain ⟨D, hDdeg, hDzero, hDactual⟩ := firstPrefixDefect_certificate m blockStart i hi
  let x := jointSourceVariable m blockStart (xVar m)
  let b := X (xVar m) * X (yVar m i)
  have hb : b ∈ originalGenerators m blockStart := branch_mem_generators m blockStart i
  let B := generatorPlaceholder m blockStart b hb
  refine ⟨x * D + B, ?_, ?_, ?_⟩
  · have hprod : (x * D).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul x D).trans
        (by have hx : x.totalDegree ≤ 1 :=
              jointSourceVariable_degree m blockStart (xVar m)
            omega)
    have hB : B.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart b hb
    exact (MvPolynomial.totalDegree_add (x * D) B).trans
      (max_le hprod (by omega))
  · rw [map_add, map_mul, hDzero, mul_zero]
    change 0 + MvPolynomial.aeval (zeroPlaceholders m blockStart)
      (generatorPlaceholder m blockStart b hb) = 0
    rw [generatorPlaceholder_zero]
    simp
  · rw [map_add, map_mul, hDactual]
    change MvPolynomial.aeval (substituteGenerators m blockStart)
        (jointSourceVariable m blockStart (xVar m)) *
        (1 + X (yVar m i) + X (pVar m i)) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart b hb) =
        X (xVar m) * (1 + X (pVar m i))
    rw [jointSourceVariable_actual, generatorPlaceholder_actual]
    symm
    convert firstPrefixStep (X (xVar m)) (X (yVar m i)) (X (pVar m i)) using 1 <;>
      simp [b, add_comm]

/-- Continue the degree-two block derivation across a non-start position. -/
theorem blockPrefixCertificate_step (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : ¬ (i.val = 0 ∨ blockStart i = true))
    (hprev : HasBlockPrefixCertificate m blockStart
      ⟨i.val - 1, by have := i.isLt; omega⟩) :
    HasBlockPrefixCertificate m blockStart i := by
  obtain ⟨P, hPdeg, hPzero, hPactual⟩ := hprev
  obtain ⟨D, hDdeg, hDzero, hDactual⟩ := laterPrefixDefect_certificate m blockStart i hi
  let x := jointSourceVariable m blockStart (xVar m)
  let p := jointSourceVariable m blockStart
    (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)
  let b := X (xVar m) * X (yVar m i)
  have hb : b ∈ originalGenerators m blockStart := branch_mem_generators m blockStart i
  let B := generatorPlaceholder m blockStart b hb
  refine ⟨P + p * B + x * D, ?_, ?_, ?_⟩
  · have hp : p.totalDegree ≤ 1 := jointSourceVariable_degree m blockStart _
    have hx : x.totalDegree ≤ 1 := jointSourceVariable_degree m blockStart _
    have hB : B.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart b hb
    have hpb : (p * B).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul p B).trans (by omega)
    have hxd : (x * D).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul x D).trans (by omega)
    have hsum : (P + p * B).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add P (p * B)).trans (max_le hPdeg hpb)
    exact (MvPolynomial.totalDegree_add (P + p * B) (x * D)).trans (max_le hsum hxd)
  · rw [map_add, map_add, map_mul, map_mul, hPzero, hDzero, mul_zero]
    change 0 + MvPolynomial.aeval (zeroPlaceholders m blockStart) p *
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart b hb) + 0 = 0
    rw [generatorPlaceholder_zero]
    simp
  · rw [map_add, map_add, map_mul, map_mul, hPactual, hDactual]
    change X (xVar m) *
        (1 + X (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (jointSourceVariable m blockStart
          (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)) *
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart b hb) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (jointSourceVariable m blockStart (xVar m)) *
        (X (pVar m i) +
          X (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩) * (1 + X (yVar m i))) =
      X (xVar m) * (1 + X (pVar m i))
    rw [jointSourceVariable_actual, generatorPlaceholder_actual, jointSourceVariable_actual]
    symm
    exact laterPrefixStep _ _ _ _

/-- Every block prefix has a degree-two derivation, independently of its length. -/
theorem blockPrefixCertificate_all (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) : HasBlockPrefixCertificate m blockStart i := by
  have hall : ∀ n, ∀ hn : n < m,
      HasBlockPrefixCertificate m blockStart ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      let j : Fin m := ⟨n, hn⟩
      by_cases hj : j.val = 0 ∨ blockStart j = true
      · exact blockPrefixCertificate_start m blockStart j hj
      · apply blockPrefixCertificate_step m blockStart j hj
        have hlt : n - 1 < n := by
          have hn0 : n ≠ 0 := by
            intro h
            exact hj (Or.inl h)
          omega
        exact ih (n - 1) hlt (by omega)
  exact hall i.val i.isLt

/-- A list of block tails, interpreted in the original polynomial ring. -/
def tailListProduct (m : ℕ) (tails : List (Fin m)) : Poly (2*m+1) :=
  (tails.map fun i => X (pVar m i)).prod

theorem blockTailTelescope_step {n : ℕ} (x p r : Poly n) :
    x * (1 + p * r) = x * (1 + p) + p * (x * (1 + r)) := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  ring_nf
  rw [h2]
  simp

/-- Tails telescope using only their individual degree-two certificates. -/
theorem groupedTailList_certificate (m : ℕ) (blockStart : Fin m → Bool)
    (tails : List (Fin m)) :
    ∃ C : JointPoly m blockStart, C.totalDegree ≤ tails.length + 1 ∧
      MvPolynomial.aeval (zeroPlaceholders m blockStart) C = 0 ∧
      MvPolynomial.aeval (substituteGenerators m blockStart) C =
        X (xVar m) * (1 + tailListProduct m tails) := by
  induction tails with
  | nil =>
      have h2 : (2 : Poly (2*m+1)) = 0 := by
        change ((2 : ℕ) : Poly (2*m+1)) = 0
        rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
      refine ⟨0, by simp, by simp, ?_⟩
      simp only [map_zero, tailListProduct, List.map_nil, List.prod_nil]
      rw [show (1 : Poly (2*m+1)) + 1 = 2 by norm_num, h2]
      simp
  | cons i tails ih =>
      obtain ⟨H, hHdeg, hHzero, hHactual⟩ := blockPrefixCertificate_all m blockStart i
      obtain ⟨T, hTdeg, hTzero, hTactual⟩ := ih
      let P := jointSourceVariable m blockStart (pVar m i)
      refine ⟨H + P*T, ?_, ?_, ?_⟩
      · have hP : P.totalDegree ≤ 1 := jointSourceVariable_degree m blockStart (pVar m i)
        have hPT : (P*T).totalDegree ≤ tails.length + 2 :=
          (MvPolynomial.totalDegree_mul P T).trans (by omega)
        simpa only [List.length_cons] using
          (MvPolynomial.totalDegree_add H (P*T)).trans (max_le (by omega) hPT)
      · rw [map_add, map_mul, hHzero, hTzero, mul_zero, add_zero]
      · rw [map_add, map_mul, hHactual, hTactual]
        change X (xVar m) * (1 + X (pVar m i)) +
          MvPolynomial.aeval (substituteGenerators m blockStart)
            (jointSourceVariable m blockStart (pVar m i)) *
            (X (xVar m) * (1 + tailListProduct m tails)) =
          X (xVar m) * (1 + X (pVar m i) * tailListProduct m tails)
        rw [jointSourceVariable_actual]
        exact (blockTailTelescope_step _ _ _).symm

theorem blockTailListProduct_eq (m : ℕ) (blockStart : Fin m → Bool) :
    tailListProduct m (blockEnds m blockStart).toList =
      ∏ i ∈ blockEnds m blockStart, blockTailPolynomial m i := by
  unfold tailListProduct blockTailPolynomial
  rw [Finset.prod_eq_multiset_prod]
  exact Multiset.prod_map_toList (blockEnds m blockStart).val (fun i => X (pVar m i))

theorem unit_mem_generators (m : ℕ) (blockStart : Fin m → Bool) :
    1 + X (xVar m) ∈ originalGenerators m blockStart := by
  simp [originalGenerators]

theorem groupFallback_mem_generators (m : ℕ) (blockStart : Fin m → Bool) :
    groupedFallback m blockStart ∈ originalGenerators m blockStart := by
  simp [originalGenerators]

theorem completeGroupedCertificateIdentity {n : ℕ} (x t : Poly n) :
    (1 + x) + x * t + x * (1 + t) = 1 := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  ring_nf
  rw [h2]
  simp

/-- All valid partitions admit an IPS refutation with joint source degree at most k+1. -/
theorem groupedStar_degree_at_most_succ (m : ℕ) (blockStart : Fin m → Bool)
    (hshape : BlockShape m blockStart) :
    IPSDegreeAtMost m blockStart (blockCount m blockStart + 1) := by
  rcases hshape with ⟨hm, hfirst⟩
  let tails := (blockEnds m blockStart).toList
  have hlen : tails.length = blockCount m blockStart := by
    rw [Finset.length_toList, blockEnds_card_eq_starts blockStart hm hfirst]
    rfl
  obtain ⟨T, hTdeg, hTzero, hTactual⟩ := groupedTailList_certificate m blockStart tails
  let u := 1 + X (xVar m)
  let g := groupedFallback m blockStart
  have hu : u ∈ originalGenerators m blockStart := unit_mem_generators m blockStart
  have hg : g ∈ originalGenerators m blockStart := groupFallback_mem_generators m blockStart
  let U := generatorPlaceholder m blockStart u hu
  let G := generatorPlaceholder m blockStart g hg
  refine ⟨U + G + T, ⟨?_, ?_⟩, ?_⟩
  · rw [map_add, map_add, hTzero]
    change MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart u hu) +
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart g hg) + 0 = 0
    rw [generatorPlaceholder_zero, generatorPlaceholder_zero]
    simp
  · rw [map_add, map_add, hTactual]
    change MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart u hu) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart g hg) +
      X (xVar m) * (1 + tailListProduct m tails) = 1
    rw [generatorPlaceholder_actual, generatorPlaceholder_actual]
    change (1 + X (xVar m)) + groupedFallback m blockStart +
      X (xVar m) * (1 + tailListProduct m (blockEnds m blockStart).toList) = 1
    rw [blockTailListProduct_eq]
    exact completeGroupedCertificateIdentity _ _
  · have hU : U.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart u hu
    have hG : G.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart g hg
    have hUG : (U + G).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add U G).trans (max_le hU hG)
    have hT : T.totalDegree ≤ blockCount m blockStart + 1 := by omega
    exact (MvPolynomial.totalDegree_add (U + G) T).trans
      (max_le (by omega) hT)

end
end P06GroupedStar

-- Source module: GroupedLower
namespace P06GroupedStar

open Classical

/-- Every IPS certificate has positive joint total degree. -/
theorem ipsDegreeAtLeast_one (m : ℕ) (blockStart : Fin m → Bool) :
    IPSDegreeAtLeast m blockStart 1 := by
  intro C hC
  by_contra h
  have hdeg : C.totalDegree = 0 := by omega
  have hconst : C = MvPolynomial.C (C.coeff 0) := by
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg)
  rcases hC with ⟨hzero, hone⟩
  rw [hconst] at hzero hone
  simp only [MvPolynomial.aeval_C] at hzero hone
  rw [hzero] at hone
  exact one_ne_zero hone.symm

noncomputable section

/-- The source-variable restriction to the block-index cube. -/
def groupedCubeSource {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) :
    Fin (2 * m + 1) → F2 :=
  fun v =>
    if hv : v.val = 0 then 1
    else if hy : v.val ≤ m then
      let i : Fin m := ⟨v.val - 1, by omega⟩
      if blockStart i then 1 + q (positionBlock blockStart hm hfirst i) else 0
    else
      let i : Fin m := ⟨v.val - (m + 1), by omega⟩
      q (positionBlock blockStart hm hfirst i)

theorem groupedCubeSource_x {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) :
    groupedCubeSource blockStart hm hfirst q (xVar m) = 1 := by
  simp [groupedCubeSource, xVar]

theorem groupedCubeSource_y {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m) :
    groupedCubeSource blockStart hm hfirst q (yVar m i) =
      if blockStart i then 1 + q (positionBlock blockStart hm hfirst i) else 0 := by
  simp [groupedCubeSource, yVar]

theorem groupedCubeSource_p {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m) :
    groupedCubeSource blockStart hm hfirst q (pVar m i) =
      q (positionBlock blockStart hm hfirst i) := by
  simp [groupedCubeSource, pVar]

/-- The affine-polynomial form of the cube source substitution. -/
noncomputable def groupedCubeSourcePoly {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) :
    Fin (2 * m + 1) → Poly (blockCount m blockStart) :=
  fun v =>
    if hv : v.val = 0 then 1
    else if hy : v.val ≤ m then
      let i : Fin m := ⟨v.val - 1, by omega⟩
      if blockStart i then
        1 + X (positionBlock blockStart hm hfirst i)
      else 0
    else
      let i : Fin m := ⟨v.val - (m + 1), by omega⟩
      X (positionBlock blockStart hm hfirst i)

theorem groupedCubeSourcePoly_eval {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (v : Fin (2 * m + 1)) :
    MvPolynomial.eval q (groupedCubeSourcePoly blockStart hm hfirst v) =
      groupedCubeSource blockStart hm hfirst q v := by
  by_cases hv : v.val = 0
  · simp [groupedCubeSourcePoly, groupedCubeSource, hv]
  · by_cases hy : v.val ≤ m
    · let i : Fin m := ⟨v.val - 1, by omega⟩
      by_cases hstart : blockStart i
      · simp [groupedCubeSourcePoly, groupedCubeSource, hv, hy, i, hstart, X]
      · simp [groupedCubeSourcePoly, groupedCubeSource, hv, hy, i, hstart, X]
    · simp [groupedCubeSourcePoly, groupedCubeSource, hv, hy, X]

theorem groupedCube_one_add_X_degree {k : ℕ} (j : Fin k) :
    (1 + X j : Poly k).totalDegree ≤ 1 := by
  have hx : (X j : Poly k).totalDegree = 1 := MvPolynomial.totalDegree_X j
  calc
    _ ≤ max (MvPolynomial.totalDegree (1 : Poly k))
        (MvPolynomial.totalDegree (X j)) := MvPolynomial.totalDegree_add _ _
    _ ≤ 1 := by simp [hx]

theorem groupedCubeSourcePoly_degree {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true) (v : Fin (2 * m + 1)) :
    (groupedCubeSourcePoly blockStart hm hfirst v).totalDegree ≤ 1 := by
  unfold groupedCubeSourcePoly
  split_ifs with hv hy
  · simp
  · dsimp
    split_ifs with hstart
    · exact groupedCube_one_add_X_degree _
    · simp
  · exact le_of_eq (MvPolynomial.totalDegree_X _)

/-- At a block start the source restriction satisfies pᵢ + yᵢ = 1. -/
theorem groupedCube_firstPrefix_relation {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (i : Fin m) (hstart : i.val = 0 ∨ blockStart i = true) :
    groupedCubeSource blockStart hm hfirst q (pVar m i) +
      groupedCubeSource blockStart hm hfirst q (yVar m i) = 1 := by
  have hi : blockStart i = true := by
    rcases hstart with hz | hs
    · have heq : i = ⟨0, hm⟩ := Fin.ext hz
      simpa [heq] using hfirst
    · exact hs
  rw [groupedCubeSource_p, groupedCubeSource_y, if_pos hi]
  have hadd : q (positionBlock blockStart hm hfirst i) +
      (1 + q (positionBlock blockStart hm hfirst i)) = 1 := by
    calc
      _ = (q (positionBlock blockStart hm hfirst i) +
        q (positionBlock blockStart hm hfirst i)) + 1 := by ac_rfl
      _ = 1 := by rw [ZModModule.add_self]; simp
  exact hadd

/-- Away from starts, adjacent source prefix variables agree and yᵢ is zero. -/
theorem groupedCube_laterPrefix_relation {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (i : Fin m) (hnot : blockStart i = false) :
    (groupedCubeSource blockStart hm hfirst q
      (pVar m ⟨i.val - 1, by
        have hpos : 0 < i.val := by
          by_contra hz
          have : i.val = 0 := Nat.eq_zero_of_not_pos hz
          have heq : i = ⟨0, hm⟩ := Fin.ext this
          simp [heq, hfirst] at hnot
        omega⟩)) *
      (1 + groupedCubeSource blockStart hm hfirst q (yVar m i)) =
      groupedCubeSource blockStart hm hfirst q (pVar m i) := by
  have hpos : 0 < i.val := by
    by_contra hz
    have hzero : i.val = 0 := Nat.eq_zero_of_not_pos hz
    have heq : i = ⟨0, hm⟩ := Fin.ext hzero
    simp [heq, hfirst] at hnot
  have hrank := positionBlock_same_without_start blockStart hm hfirst i hpos hnot
  rw [groupedCubeSource_p, groupedCubeSource_y, groupedCubeSource_p]
  simp [hnot]
  rw [hrank]

theorem groupedCube_boolAxiom_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (v : Fin (2 * m + 1)) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (boolAxiom v) = 0 := by
  have hbool (a : F2) : a * a + a = 0 := by
    fin_cases a <;> decide
  simp only [boolAxiom, MvPolynomial.eval_add, MvPolynomial.eval_mul,
    X, MvPolynomial.eval_X]
  exact hbool _

theorem groupedCube_unit_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (1 + X (xVar m)) = 0 := by
  simp [X, MvPolynomial.eval_add, groupedCubeSource_x, ZModModule.add_self]

theorem groupedCube_branch_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (X (xVar m) * X (yVar m i)) =
        if blockStart i then 1 + q (positionBlock blockStart hm hfirst i) else 0 := by
  rw [MvPolynomial.eval_mul]
  simp [X, groupedCubeSource_x, groupedCubeSource_y]


theorem groupedCube_pointIndicator_ne_zero_iff {n t : ℕ}
    (f : Fin n → F2) (vars : Fin t → Fin n) (a : Fin t → Bool) :
    MvPolynomial.eval f (pointIndicator vars a) ≠ 0 ↔
      ∀ j, (if a j then f (vars j) else 1 + f (vars j)) ≠ 0 := by
  letI : NoZeroDivisors F2 := ⟨by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim ((by decide : (1 : F2) * 1 ≠ 0) hxy)⟩
  simp only [pointIndicator, MvPolynomial.eval_prod, falseAt]
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ]
  constructor
  · intro h j
    specialize h j
    by_cases hj : a j <;> simpa [hj, X] using h
  · intro h j
    specialize h j
    by_cases hj : a j <;> simpa [hj, X] using h

theorem groupedCube_factor_nezero {a : F2} {b : Bool}
    (h : (if b then a else 1 + a) ≠ 0) :
    a = if b then 1 else 0 := by
  cases b with
  | false =>
    fin_cases a
    · rfl
    · have hh : (1 : F2) + 1 = 0 := by decide
      exact False.elim (h hh)
  | true =>
    fin_cases a
    · exact False.elim (h (by decide))
    · rfl

private theorem groupedCube_firstBadPoint_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m)
    (hstart : i.val = 0 ∨ blockStart i = true)
    (a : Fin 2 → Bool)
    (ha : a ∈ Finset.univ.filter fun a : Fin 2 → Bool => a 1 != !a 0) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (pointIndicator (fun j => if j.val = 0 then yVar m i else pVar m i) a) = 0 := by
  by_contra hne
  have hmatch := (groupedCube_pointIndicator_ne_zero_iff
    (groupedCubeSource blockStart hm hfirst q)
    (fun j => if j.val = 0 then yVar m i else pVar m i) a).mp hne
  have hy : groupedCubeSource blockStart hm hfirst q (yVar m i) =
      if a 0 then 1 else 0 := by
    simpa using groupedCube_factor_nezero (hmatch 0)
  have hp : groupedCubeSource blockStart hm hfirst q (pVar m i) =
      if a 1 then 1 else 0 := by
    simpa using groupedCube_factor_nezero (hmatch 1)
  have hrel := groupedCube_firstPrefix_relation blockStart hm hfirst q i hstart
  rw [hy, hp] at hrel
  have hgood : a 1 = !a 0 := by
    cases h0 : a 0 <;> cases h1 : a 1 <;>
      simp_all [ZModModule.add_self]
  have hbad : a 1 ≠ !a 0 := by
    simpa using (Finset.mem_filter.mp ha).2
  exact hbad hgood

private theorem groupedCube_laterBadPoint_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m)
    (hnot : blockStart i = false) (a : Fin 3 → Bool)
    (ha : a ∈ Finset.univ.filter fun a : Fin 3 → Bool =>
      !prefixOK (a 0) (a 1) (a 2)) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (pointIndicator (fun j =>
        if j.val = 0 then pVar m ⟨i.val - 1, by
          have hpos : 0 < i.val := by
            by_contra hz
            have hzero : i.val = 0 := Nat.eq_zero_of_not_pos hz
            have heq : i = ⟨0, hm⟩ := Fin.ext hzero
            simp [heq, hfirst] at hnot
          omega⟩
        else if j.val = 1 then yVar m i else pVar m i) a) = 0 := by
  by_contra hne
  have hmatch := (groupedCube_pointIndicator_ne_zero_iff
    (groupedCubeSource blockStart hm hfirst q)
    (fun j => if j.val = 0 then pVar m ⟨i.val - 1, by
      have hpos : 0 < i.val := by
        by_contra hz
        have hzero : i.val = 0 := Nat.eq_zero_of_not_pos hz
        have heq : i = ⟨0, hm⟩ := Fin.ext hzero
        simp [heq, hfirst] at hnot
      omega⟩ else if j.val = 1 then yVar m i else pVar m i) a).mp hne
  have hp0 : groupedCubeSource blockStart hm hfirst q
      (pVar m ⟨i.val - 1, by
        have hpos : 0 < i.val := by
          by_contra hz
          have hzero : i.val = 0 := Nat.eq_zero_of_not_pos hz
          have heq : i = ⟨0, hm⟩ := Fin.ext hzero
          simp [heq, hfirst] at hnot
        omega⟩) = if a 0 then 1 else 0 := by
    simpa using groupedCube_factor_nezero (hmatch 0)
  have hy : groupedCubeSource blockStart hm hfirst q (yVar m i) =
      if a 1 then 1 else 0 := by
    simpa using groupedCube_factor_nezero (hmatch 1)
  have hp1 : groupedCubeSource blockStart hm hfirst q (pVar m i) =
      if a 2 then 1 else 0 := by
    simpa using groupedCube_factor_nezero (hmatch 2)
  have hrel := groupedCube_laterPrefix_relation blockStart hm hfirst q i hnot
  rw [hp0, hy, hp1] at hrel
  have hgood : prefixOK (a 0) (a 1) (a 2) := by
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
      simp_all [prefixOK, ZModModule.add_self]
  have hbad := (Finset.mem_filter.mp ha).2
  simp [hgood] at hbad

private theorem groupedCube_firstPrefixBad_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m)
    (hstart : i.val = 0 ∨ blockStart i = true)
    (g : Poly (2 * m + 1)) (hg : g ∈ firstPrefixBad m i) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q) g = 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  apply groupedCube_firstBadPoint_eval blockStart hm hfirst q i hstart a
  simpa using ha

private theorem groupedCube_laterPrefixBad_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m)
    (hnot : blockStart i = false) (g : Poly (2 * m + 1))
    (hg : g ∈ laterPrefixBad m i (by
      have hpos : 0 < i.val := by
        by_contra hz
        have hzero : i.val = 0 := Nat.eq_zero_of_not_pos hz
        have heq : i = ⟨0, hm⟩ := Fin.ext hzero
        simp [heq, hfirst] at hnot
      exact hpos)) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q) g = 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  apply groupedCube_laterBadPoint_eval blockStart hm hfirst q i hnot a
  simpa using ha

private theorem groupedCube_prefixBad_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (i : Fin m) (g : Poly (2 * m + 1)) (hg : g ∈ prefixBad m blockStart i) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q) g = 0 := by
  unfold prefixBad at hg
  split_ifs at hg with h
  · exact groupedCube_firstPrefixBad_eval blockStart hm hfirst q i h g hg
  · have hnot : blockStart i = false := by
      cases hi : blockStart i with
      | false => rfl
      | true => exact False.elim (h (Or.inr hi))
    exact groupedCube_laterPrefixBad_eval blockStart hm hfirst q i hnot g hg

private theorem groupedCube_prefixFlatMap_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (g : Poly (2 * m + 1))
    (hg : g ∈ Finset.univ.toList.flatMap (prefixBad m blockStart)) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q) g = 0 := by
  obtain ⟨i, hi, hgi⟩ := List.mem_flatMap.mp hg
  exact groupedCube_prefixBad_eval blockStart hm hfirst q i g hgi

/-- The global fallback vanishes whenever at least one block coordinate is 0. -/
theorem groupedCube_globalFallback_eq_zero {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (b : Fin (blockCount m blockStart)) (hb : q b = 0) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (globalFallback m) = 0 := by
  obtain ⟨i, hi, hbi⟩ :=
    positionBlock_surjective_on_starts blockStart hm hfirst b
  unfold globalFallback
  rw [MvPolynomial.eval_mul]
  simp only [X, MvPolynomial.eval_X, groupedCubeSource_x]
  rw [MvPolynomial.eval_prod]
  simp only [one_mul]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [groupedCubeSource_y, hi, hbi, hb, ZModModule.add_self]

/-- The grouped fallback vanishes whenever a block coordinate is 0. -/
theorem groupedCube_groupedFallback_eq_zero {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (b : Fin (blockCount m blockStart)) (hb : q b = 0) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (groupedFallback m blockStart) = 0 := by
  obtain ⟨i, hi, hbi⟩ :=
    positionBlock_surjective_on_ends blockStart hm hfirst b
  unfold groupedFallback
  rw [MvPolynomial.eval_mul]
  simp only [X, MvPolynomial.eval_X, groupedCubeSource_x]
  rw [MvPolynomial.eval_prod]
  simp only [one_mul]
  apply Finset.prod_eq_zero hi
  simp [blockTailPolynomial, X, groupedCubeSource_p, hbi, hb]

def groupedCubePrefixClauseCount (m : ℕ) (blockStart : Fin m → Bool) : ℕ :=
  (Finset.univ.toList.flatMap (prefixBad m blockStart)).length

theorem groupedCube_originalGenerators_length (m : ℕ) (blockStart : Fin m → Bool) :
    (originalGenerators m blockStart).length =
      (2 * m + 1) + 1 + m +
        groupedCubePrefixClauseCount m blockStart + 2 := by
  simp [originalGenerators, groupedCubePrefixClauseCount]
  omega

def groupedCubeBranchPlaceholderIndex {m : ℕ} {blockStart : Fin m → Bool}
    (i : Fin m) : Fin (originalGenerators m blockStart).length :=
  ⟨2 * m + 2 + i.val, by
    rw [groupedCube_originalGenerators_length]
    omega⟩

noncomputable def groupedCubeBranchListIndex {m : ℕ} (hm : 0 < m) (j : ℕ) : Fin m :=
  Finset.univ.toList.getD j ⟨0, hm⟩

noncomputable def groupedCubePlaceholderPoly {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (j : Fin (originalGenerators m blockStart).length) :
    Poly (blockCount m blockStart) :=
  if hbranch : 2 * m + 2 ≤ j.val ∧ j.val < 3 * m + 2 then
    let i := groupedCubeBranchListIndex hm (j.val - (2 * m + 2))
    if blockStart i then 1 + X (positionBlock blockStart hm hfirst i) else 0
  else 0

theorem groupedCubePlaceholderPoly_degree {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (j : Fin (originalGenerators m blockStart).length) :
    (groupedCubePlaceholderPoly blockStart hm hfirst j).totalDegree ≤ 1 := by
  unfold groupedCubePlaceholderPoly
  split_ifs with hbranch
  · dsimp
    split_ifs
    · exact groupedCube_one_add_X_degree _
    · simp
  · simp

noncomputable def groupedCubeFormalSubstitution {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true) :
    jointVariables m blockStart → Poly (blockCount m blockStart)
  | Sum.inl v => groupedCubeSourcePoly blockStart hm hfirst v
  | Sum.inr j => groupedCubePlaceholderPoly blockStart hm hfirst j

theorem groupedCubeFormalSubstitution_degree {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (v : jointVariables m blockStart) :
    (groupedCubeFormalSubstitution blockStart hm hfirst v).totalDegree ≤ 1 := by
  cases v with
  | inl v => exact groupedCubeSourcePoly_degree blockStart hm hfirst v
  | inr j => exact groupedCubePlaceholderPoly_degree blockStart hm hfirst j

theorem groupedCubeFormalSubstitution_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (C : JointPoly m blockStart) :
    MvPolynomial.eval q
        (MvPolynomial.aeval (groupedCubeFormalSubstitution blockStart hm hfirst) C) =
      MvPolynomial.eval₂ (RingHom.id F2)
        (fun v => MvPolynomial.eval q
          (groupedCubeFormalSubstitution blockStart hm hfirst v)) C := by
  change MvPolynomial.eval q
      (MvPolynomial.eval₂ MvPolynomial.C
        (groupedCubeFormalSubstitution blockStart hm hfirst) C) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hcoeff :
      (MvPolynomial.eval q).comp MvPolynomial.C = RingHom.id F2 := by
    ext a
    simp
  have hvars :
      (MvPolynomial.eval q) ∘
        groupedCubeFormalSubstitution blockStart hm hfirst =
        fun v => MvPolynomial.eval q
          (groupedCubeFormalSubstitution blockStart hm hfirst v) := rfl
  rw [hcoeff, hvars]

theorem groupedCubePlaceholderPoly_branch_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m) :
    MvPolynomial.eval q
      (groupedCubePlaceholderPoly blockStart hm hfirst
        (groupedCubeBranchPlaceholderIndex (blockStart := blockStart) i)) =
      let b := groupedCubeBranchListIndex hm i.val
      if blockStart b then 1 + q (positionBlock blockStart hm hfirst b) else 0 := by
  let b := groupedCubeBranchListIndex hm i.val
  have hbranch : 2 * m + 2 ≤
      (groupedCubeBranchPlaceholderIndex (blockStart := blockStart) i).val ∧
      (groupedCubeBranchPlaceholderIndex (blockStart := blockStart) i).val < 3 * m + 2 := by
    simp [groupedCubeBranchPlaceholderIndex]
    omega
  have hsmall : 2 * m + 2 + i.val < 3 * m + 2 := by omega
  unfold groupedCubePlaceholderPoly
  rw [dif_pos hbranch]
  dsimp [groupedCubeBranchPlaceholderIndex]
  have hoff : 2 * m + 2 + i.val - (2 * m + 2) = i.val := by omega
  rw [hoff]
  change MvPolynomial.eval q
      (if blockStart b then 1 + X (positionBlock blockStart hm hfirst b) else 0) =
    if blockStart b then 1 + q (positionBlock blockStart hm hfirst b) else 0
  by_cases hs : blockStart b <;> simp [hs, X]

theorem groupedCube_branchSlot_generator {m : ℕ} {blockStart : Fin m → Bool}
    (hm : 0 < m) (i : Fin m) :
    (originalGenerators m blockStart).getD
      (groupedCubeBranchPlaceholderIndex (blockStart := blockStart) i).val 0 =
      X (xVar m) *
        X (yVar m (groupedCubeBranchListIndex hm i.val)) := by
  let A := Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))
  let B := Finset.univ.toList.map fun j : Fin m =>
    X (xVar m) * X (yVar m j)
  let P := Finset.univ.toList.flatMap (prefixBad m blockStart)
  have hA : A.length = 2 * m + 1 := by simp [A]
  have hB : B.length = m := by simp [B]
  have hAB : (A ++ [1 + X (xVar m)]).length = 2 * m + 2 := by
    simp [hA]
  have hbefore : ((A ++ [1 + X (xVar m)]) ++ B).length = 3 * m + 2 := by
    simp [hA, hB]
    omega
  have houter :
      2 * m + 2 + i.val < (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length := by
    simp [hbefore]
    omega
  have hmiddle :
      2 * m + 2 + i.val < ((A ++ [1 + X (xVar m)]) ++ B).length := by
    rw [hbefore]
    omega
  have hprefix : (A ++ [1 + X (xVar m)]).length ≤ 2 * m + 2 + i.val := by
    rw [hAB]
    omega
  change (((A ++ [1 + X (xVar m)]) ++ B ++ P) ++
      [globalFallback m, groupedFallback m blockStart]).getD
      (2 * m + 2 + i.val) 0 = _
  rw [List.getD_append _ _ _ _ houter]
  rw [List.getD_append _ _ _ _ hmiddle]
  rw [List.getD_append_right _ _ _ _ hprefix]
  have hsub : 2 * m + 2 + i.val - (A ++ [1 + X (xVar m)]).length = i.val := by
    rw [hAB]
    omega
  rw [hsub]
  have hget : B.getD i.val 0 = B[i.val] :=
    List.getD_eq_getElem _ _ (by simpa [hB] using i.isLt)
  rw [hget]
  have hlist : (Finset.univ.toList : List (Fin m)).length = m := by simp
  have hindex : groupedCubeBranchListIndex hm i.val = Finset.univ.toList[i.val] := by
    unfold groupedCubeBranchListIndex
    exact List.getD_eq_getElem _ _ (by rw [hlist]; exact i.isLt)
  simp [A, B, P, hindex, X]

theorem groupedCube_getD_mem {α : Type*} (l : List α) (j : ℕ)
    (d : α) (hj : j < l.length) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

theorem groupedCube_prefixSlot_mem {m : ℕ} {blockStart : Fin m → Bool}
    (j : Fin (originalGenerators m blockStart).length)
    (hlo : 3 * m + 2 ≤ j.val)
    (hhi : j.val < 3 * m + 2 + groupedCubePrefixClauseCount m blockStart) :
    (originalGenerators m blockStart).getD j.val 0 ∈
      Finset.univ.toList.flatMap (prefixBad m blockStart) := by
  let A := Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))
  let B := Finset.univ.toList.map fun i : Fin m =>
    X (xVar m) * X (yVar m i)
  let P := Finset.univ.toList.flatMap (prefixBad m blockStart)
  have hA : A.length = 2 * m + 1 := by simp [A]
  have hB : B.length = m := by simp [B]
  have hAB : ((A ++ [1 + X (xVar m)]) ++ B).length = 3 * m + 2 := by
    simp [hA, hB]
    omega
  have hP : P.length = groupedCubePrefixClauseCount m blockStart := rfl
  have hwhole : (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length =
      3 * m + 2 + groupedCubePrefixClauseCount m blockStart := by
    rw [List.length_append, hAB, hP]
  have hj : j.val < (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length := by
    rw [hwhole]
    exact hhi
  change ((((A ++ [1 + X (xVar m)]) ++ B) ++ P) ++
      [globalFallback m, groupedFallback m blockStart]).getD j.val 0 ∈ P
  rw [List.getD_append _ _ _ _ hj]
  rw [List.getD_append_right _ _ _ _ (by rw [hAB]; exact hlo)]
  apply groupedCube_getD_mem P _ 0
  rw [hP]
  omega

theorem groupedCube_boolSlot_mem {m : ℕ} {blockStart : Fin m → Bool}
    (j : Fin (originalGenerators m blockStart).length)
    (hj : j.val < 2 * m + 1) :
    (originalGenerators m blockStart).getD j.val 0 ∈
      Finset.univ.toList.map (boolAxiom (n := 2 * m + 1)) := by
  let A := Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))
  let B := Finset.univ.toList.map fun i : Fin m =>
    X (xVar m) * X (yVar m i)
  let P := Finset.univ.toList.flatMap (prefixBad m blockStart)
  have hA : A.length = 2 * m + 1 := by simp [A]
  have hB : B.length = m := by simp [B]
  have hAB : ((A ++ [1 + X (xVar m)]) ++ B).length = 3 * m + 2 := by
    simp [hA, hB]
    omega
  have hP : P.length = groupedCubePrefixClauseCount m blockStart := rfl
  have hleft :
      (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length =
        3 * m + 2 + groupedCubePrefixClauseCount m blockStart := by
    rw [List.length_append, hAB, hP]
  have hjleft : j.val < (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length := by
    rw [hleft]
    omega
  have hjAB : j.val < ((A ++ [1 + X (xVar m)]) ++ B).length := by
    rw [hAB]
    omega
  have hjA : j.val < A.length := by
    rw [hA]
    exact hj
  change ((((A ++ [1 + X (xVar m)]) ++ B) ++ P) ++
      [globalFallback m, groupedFallback m blockStart]).getD j.val 0 ∈ A
  rw [List.getD_append _ _ _ _ hjleft]
  rw [List.getD_append _ _ _ _ hjAB]
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ hjA]
  exact groupedCube_getD_mem A j.val 0 hjA

theorem groupedCube_unitSlot_mem {m : ℕ} {blockStart : Fin m → Bool}
    (j : Fin (originalGenerators m blockStart).length)
    (hj : j.val = 2 * m + 1) :
    (originalGenerators m blockStart).getD j.val 0 ∈
      [1 + X (xVar m)] := by
  let A := Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))
  let B := Finset.univ.toList.map fun i : Fin m =>
    X (xVar m) * X (yVar m i)
  let P := Finset.univ.toList.flatMap (prefixBad m blockStart)
  have hA : A.length = 2 * m + 1 := by simp [A]
  have hB : B.length = m := by simp [B]
  have hAB : ((A ++ [1 + X (xVar m)]) ++ B).length = 3 * m + 2 := by
    simp [hA, hB]
    omega
  have hP : P.length = groupedCubePrefixClauseCount m blockStart := rfl
  have hleft :
      (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length =
        3 * m + 2 + groupedCubePrefixClauseCount m blockStart := by
    rw [List.length_append, hAB, hP]
  have hjleft : j.val < (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length := by
    rw [hleft]
    omega
  have hjAB : j.val < ((A ++ [1 + X (xVar m)]) ++ B).length := by
    rw [hAB]
    omega
  change ((((A ++ [1 + X (xVar m)]) ++ B) ++ P) ++
      [globalFallback m, groupedFallback m blockStart]).getD j.val 0 ∈
      [1 + X (xVar m)]
  rw [List.getD_append _ _ _ _ hjleft]
  rw [List.getD_append _ _ _ _ hjAB]
  rw [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by rw [hA]; omega)]
  rw [hj, hA]
  simp

theorem groupedCube_aeval_degree_le {σ : Type*} {k : ℕ}
    (f : σ → Poly k) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial σ F2) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, MvPolynomial.aeval_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have hprod :
      (d.prod fun i e => f i ^ e).totalDegree ≤
        ∑ i ∈ d.support, d i := by
    calc
      _ ≤ ∑ i ∈ d.support, (f i ^ d i).totalDegree := by
        simpa [Finsupp.prod] using
          (MvPolynomial.totalDegree_finsetProd d.support (fun i => f i ^ d i))
      _ ≤ ∑ i ∈ d.support, d i := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          (f i ^ d i).totalDegree ≤ d i * (f i).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
          _ ≤ d i := by
            have hmul := Nat.mul_le_mul_left (d i) (hf i)
            simpa using hmul
  calc
    _ ≤ (MvPolynomial.C (MvPolynomial.coeff d p) : Poly k).totalDegree +
        (d.prod fun i e => f i ^ e).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ d.support, d i := by
      apply Nat.add_le_add
      · simp
      · exact hprod
    _ ≤ p.totalDegree := by
      simpa [Finsupp.sum] using MvPolynomial.le_totalDegree (p := p) hd


/-- A non-unit block partition has strictly fewer starts than positions. -/
theorem blockCount_lt_m_of_not_allBlocksAreUnits {m : ℕ}
    (blockStart : Fin m → Bool)
    (hnot : ¬ AllBlocksAreUnits m blockStart) :
    blockCount m blockStart < m := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin m, blockStart i ≠ true := by
    by_contra h
    apply hnot
    intro i
    by_contra hfalse
    exact h ⟨i, hfalse⟩
  have hsubset : blockStarts m blockStart ⊆ Finset.univ :=
    Finset.subset_univ _
  have hne : blockStarts m blockStart ≠ Finset.univ := by
    intro heq
    have himem : i ∈ blockStarts m blockStart := by
      rw [heq]
      exact Finset.mem_univ _
    exact hi ((Finset.mem_filter.mp himem).2)
  have hstrict : blockStarts m blockStart ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hne⟩
  have hcard := Finset.card_lt_card hstrict
  simpa [blockCount] using hcard
/-- Every failure of the unit-block condition is witnessed by an interior
position that continues its preceding block. -/
theorem exists_continuation_of_not_allBlocksAreUnits {m : ℕ}
    (blockStart : Fin m → Bool) (hshape : BlockShape m blockStart)
    (hnot : ¬ AllBlocksAreUnits m blockStart) :
    ∃ i : Fin m, 0 < i.val ∧ blockStart i = false := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin m, blockStart i ≠ true := by
    by_contra h
    apply hnot
    intro i
    by_contra hfalse
    exact h ⟨i, hfalse⟩
  have hfalse : blockStart i = false := by
    cases hval : blockStart i <;> simp_all
  rcases hshape with ⟨hm, hfirst⟩
  have hpos : 0 < i.val := by
    by_contra hzero
    have hz : i.val = 0 := by omega
    have heq : i = ⟨0, hm⟩ := Fin.ext hz
    rw [heq] at hfalse
    simp [hfirst] at hfalse
  exact ⟨i, hpos, hfalse⟩


/-- In the non-unit case the target degree is exactly one above the
number of blocks; this is the arithmetic bridge used by the classification. -/
theorem classifiedDegree_eq_blockCount_add_one_of_not_allBlocksAreUnits
    (m : ℕ) (blockStart : Fin m → Bool)
    (hnot : ¬ AllBlocksAreUnits m blockStart) :
    classifiedDegree m blockStart = blockCount m blockStart + 1 := by
  simp [classifiedDegree, hnot]


/-- A slot beyond the prefix clauses contains one of the two fallback constraints. -/
theorem groupedCube_fallbackSlot_mem {m : ℕ} {blockStart : Fin m → Bool}
    (j : Fin (originalGenerators m blockStart).length)
    (hlo : 3 * m + 2 + groupedCubePrefixClauseCount m blockStart ≤ j.val) :
    (originalGenerators m blockStart).getD j.val 0 ∈
      [globalFallback m, groupedFallback m blockStart] := by
  let A := Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))
  let B := Finset.univ.toList.map fun i : Fin m => X (xVar m) * X (yVar m i)
  let P := Finset.univ.toList.flatMap (prefixBad m blockStart)
  have hA : A.length = 2 * m + 1 := by simp [A]
  have hB : B.length = m := by simp [B]
  have hleft : (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length =
      3 * m + 2 + groupedCubePrefixClauseCount m blockStart := by
    simp [hA, hB, P, groupedCubePrefixClauseCount]
    omega
  change ((((A ++ [1 + X (xVar m)]) ++ B) ++ P) ++
      [globalFallback m, groupedFallback m blockStart]).getD j.val 0 ∈
      [globalFallback m, groupedFallback m blockStart]
  rw [List.getD_append_right _ _ _ _ (by rw [hleft]; exact hlo)]
  apply groupedCube_getD_mem _ _ 0
  have hj : j.val < (2 * m + 1) + 1 + m +
      groupedCubePrefixClauseCount m blockStart + 2 := by
    simpa only [groupedCube_originalGenerators_length] using j.isLt
  rw [hleft]
  simp
  omega

/-- Off the all-one point the affine placeholder restriction agrees with
the actual substituted generator for every constraint. -/
theorem groupedCubePlaceholderPoly_actual_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (b : Fin (blockCount m blockStart)) (hb : q b = 0)
    (j : Fin (originalGenerators m blockStart).length) :
    MvPolynomial.eval q (groupedCubePlaceholderPoly blockStart hm hfirst j) =
      MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
        ((originalGenerators m blockStart).getD j.val 0) := by
  by_cases hbranch : 2 * m + 2 ≤ j.val ∧ j.val < 3 * m + 2
  · let i : Fin m := ⟨j.val - (2 * m + 2), by omega⟩
    have hj : j = groupedCubeBranchPlaceholderIndex (blockStart := blockStart) i := by
      apply Fin.ext
      dsimp [i, groupedCubeBranchPlaceholderIndex]
      omega
    rw [hj, groupedCubePlaceholderPoly_branch_eval,
      groupedCube_branchSlot_generator, groupedCube_branch_eval]
  · have hzero : MvPolynomial.eval q
        (groupedCubePlaceholderPoly blockStart hm hfirst j) = 0 := by
      simp [groupedCubePlaceholderPoly, hbranch]
    rw [hzero]
    by_cases hbool : j.val < 2 * m + 1
    · have hmem := groupedCube_boolSlot_mem j hbool
      obtain ⟨i, _, heq⟩ := List.mem_map.mp hmem
      rw [← heq]
      exact (groupedCube_boolAxiom_eval blockStart hm hfirst q i).symm
    · by_cases hunit : j.val = 2 * m + 1
      · have hmem := groupedCube_unitSlot_mem j hunit
        have heq := List.mem_singleton.mp hmem
        rw [heq]
        exact (groupedCube_unit_eval blockStart hm hfirst q).symm
      · by_cases hprefix :
            j.val < 3 * m + 2 + groupedCubePrefixClauseCount m blockStart
        · have hlo : 3 * m + 2 ≤ j.val := by omega
          exact (groupedCube_prefixFlatMap_eval blockStart hm hfirst q _
            (groupedCube_prefixSlot_mem j hlo hprefix)).symm
        · have hlo : 3 * m + 2 + groupedCubePrefixClauseCount m blockStart ≤ j.val := by omega
          have hmem := groupedCube_fallbackSlot_mem j hlo
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with heq | heq
          · rw [heq]
            exact (groupedCube_globalFallback_eq_zero blockStart hm hfirst q b hb).symm
          · rw [heq]
            exact (groupedCube_groupedFallback_eq_zero blockStart hm hfirst q b hb).symm

/-- At the all-one block assignment every formal placeholder vanishes. -/
theorem groupedCubePlaceholderPoly_one_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (hq : ∀ b, q b = 1)
    (j : Fin (originalGenerators m blockStart).length) :
    MvPolynomial.eval q (groupedCubePlaceholderPoly blockStart hm hfirst j) = 0 := by
  unfold groupedCubePlaceholderPoly
  split_ifs with hbranch
  · dsimp only
    split_ifs <;> simp [X, hq, ZModModule.add_self]
  · simp

/-- The restricted certificate is one away from the all-one block point. -/
theorem groupedCube_restriction_eval_nonone {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (C : JointPoly m blockStart) (hC : isIPSCertificate m blockStart C)
    (q : Fin (blockCount m blockStart) → F2)
    (b : Fin (blockCount m blockStart)) (hb : q b = 0) :
    MvPolynomial.eval q
      (MvPolynomial.aeval (groupedCubeFormalSubstitution blockStart hm hfirst) C) = 1 := by
  rw [groupedCubeFormalSubstitution_eval]
  have hvar : (fun v => MvPolynomial.eval q
      (groupedCubeFormalSubstitution blockStart hm hfirst v)) =
      (fun v => MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
        (substituteGenerators m blockStart v)) := by
    funext v
    cases v with
    | inl v => simp [groupedCubeFormalSubstitution, substituteGenerators,
        groupedCubeSourcePoly_eval, X]
    | inr j => exact groupedCubePlaceholderPoly_actual_eval blockStart hm hfirst q b hb j
  rw [hvar]
  have h := congrArg (MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)) hC.2
  change MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (MvPolynomial.eval₂ MvPolynomial.C (substituteGenerators m blockStart) C) = _ at h
  rw [MvPolynomial.eval₂_comp_left] at h
  have hcoeff : (MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)).comp
      MvPolynomial.C = RingHom.id F2 := by
    ext a
    simp
  rw [hcoeff] at h
  simpa only [Function.comp_def, map_one] using h

/-- The restricted certificate vanishes at the all-one block point. -/
theorem groupedCube_restriction_eval_one {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (C : JointPoly m blockStart) (hC : isIPSCertificate m blockStart C)
    (q : Fin (blockCount m blockStart) → F2)
    (hq : ∀ b, q b = 1) :
    MvPolynomial.eval q
      (MvPolynomial.aeval (groupedCubeFormalSubstitution blockStart hm hfirst) C) = 0 := by
  rw [groupedCubeFormalSubstitution_eval]
  have hvar : (fun v => MvPolynomial.eval q
      (groupedCubeFormalSubstitution blockStart hm hfirst v)) =
      (fun v => MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
        (zeroPlaceholders m blockStart v)) := by
    funext v
    cases v with
    | inl v => simp [groupedCubeFormalSubstitution, zeroPlaceholders,
        groupedCubeSourcePoly_eval, X]
    | inr j =>
        simpa [groupedCubeFormalSubstitution, zeroPlaceholders] using
          groupedCubePlaceholderPoly_one_eval blockStart hm hfirst q hq j
  rw [hvar]
  have h := congrArg (MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)) hC.1
  change MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (MvPolynomial.eval₂ MvPolynomial.C (zeroPlaceholders m blockStart) C) = _ at h
  rw [MvPolynomial.eval₂_comp_left] at h
  have hcoeff : (MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)).comp
      MvPolynomial.C = RingHom.id F2 := by
    ext a
    simp
  rw [hcoeff] at h
  simpa only [Function.comp_def, map_zero] using h

/-- Every grouped-star IPS certificate has joint degree at least the
number of blocks. The separate non-unit strengthening remains necessary
for the full exact classification. -/
theorem ipsDegreeAtLeast_blockCount (m : ℕ) (blockStart : Fin m → Bool)
    (hshape : BlockShape m blockStart) :
    IPSDegreeAtLeast m blockStart (blockCount m blockStart) := by
  rcases hshape with ⟨hm, hfirst⟩
  have hmem : (⟨0, hm⟩ : Fin m) ∈ blockStarts m blockStart := by
    simp [blockStarts, hfirst]
  have hk : 1 ≤ blockCount m blockStart := by
    exact Finset.one_le_card.mpr ⟨⟨0, hm⟩, hmem⟩
  intro C hC
  by_contra hdegree
  let H := MvPolynomial.aeval (groupedCubeFormalSubstitution blockStart hm hfirst) C
  have hH : H.totalDegree < blockCount m blockStart := by
    dsimp [H]
    have hle := groupedCube_aeval_degree_le
      (groupedCubeFormalSubstitution blockStart hm hfirst)
      (groupedCubeFormalSubstitution_degree blockStart hm hfirst) C
    omega
  have hzero := cube_sum_zero_of_totalDegree_lt H hH
  have hsum :
      (∑ q : Fin (blockCount m blockStart) → F2,
        MvPolynomial.eval₂ (RingHom.id F2) q H) =
        ∑ q : Fin (blockCount m blockStart) → F2,
          if ∀ b, q b = 1 then (0 : F2) else 1 := by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hall : ∀ b, q b = 1
    · simp only [if_pos hall]
      exact groupedCube_restriction_eval_one blockStart hm hfirst C hC q hall
    · obtain ⟨b, hb⟩ := not_forall.mp hall
      have hbzero : q b = 0 := by
        have hbinary : ∀ z : F2, z = 0 ∨ z = 1 := by
          intro z
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hbinary (q b) with hz | ho
        · exact hz
        · exact False.elim (hb ho)
      simp only [if_neg hall]
      exact groupedCube_restriction_eval_nonone blockStart hm hfirst C hC q b hbzero
  have hone := cube_sum_except_one (blockCount m blockStart) hk
  rw [hsum, hone] at hzero
  exact one_ne_zero hzero

end

end P06GroupedStar

-- Source module: GroupedFormula
noncomputable section
open Classical MvPolynomial
namespace P06GroupedStar.FM

inductive E (ι : Type*) where
  | var (v : ι) | zero | add (p q : E ι) | mul (p q : E ι)
namespace E
variable {ι : Type*}
def val : E ι → MvPolynomial ι F2 | .var v=>MvPolynomial.X v | .zero=>0 | .add p q=>p.val+q.val | .mul p q=>p.val*q.val
def size : E ι → ℕ | .var _ | .zero=>1 | .add p q | .mul p q=>p.size+q.size+1

private def ok (k : ℕ) : Gate ι→Prop | .add i j | .mul i j => i<k ∧ j<k | _=>True
private structure Tape (ι : Type*) where
  gates : List (Gate ι)
  good : ∀ i (_ : i < gates.length), match gates[i]? with | some (.add a b) | some (.mul a b) => a < i ∧ b < i | _=>True
private def Tape.val (T : Tape ι) : List (MvPolynomial ι F2) := T.gates.foldl (fun s g=>s++[evalGate (fun i=>MvPolynomial.X i) s g]) []
private def append (T : Tape ι) (g : Gate ι) (h : ok T.gates.length g) : Tape ι :=
  ⟨T.gates++[g],by
    intro i hi; by_cases hi' : i < T.gates.length
    · rw [List.getElem?_append_left hi']; exact T.good _ hi'
    · simp only [List.length_append,List.length_singleton] at hi; have he : i=T.gates.length := by omega
      subst i; rw [List.getElem?_concat_length]; cases g <;> exact h⟩
private theorem Tape.len (T : Tape ι) : T.val.length=T.gates.length := by
  have q (gs : List (Gate ι)) (vs : List (MvPolynomial ι F2)) : (gs.foldl (fun s g=>s++[evalGate (fun i=>MvPolynomial.X i) s g]) vs).length=vs.length+gs.length := by
    induction gs generalizing vs with
    | nil => simp
    | cons a gs ih => simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
  exact (q _ []).trans (Nat.zero_add _)
private def Has (T : Tape ι) (p : MvPolynomial ι F2) := ∃ i,i<T.gates.length ∧ T.val.getD i 0=p
private structure Ext (T U : Tape ι) (k : ℕ) : Prop where
  len : U.gates.length=T.gates.length+k
  preserve : ∀ i,i<T.gates.length→U.val.getD i 0=T.val.getD i 0
private theorem Ext.trans {T U V : Tape ι} {k l} (e : Ext T U k) (f : Ext U V l) : Ext T V (k+l) := ⟨by rw [f.len,e.len,Nat.add_assoc],fun i hi=>(f.preserve _ (by rw [e.len]; omega)).trans (e.preserve _ hi)⟩
private theorem Ext.keep {T U : Tape ι} {k v} (e : Ext T U k) (h : Has T v) : Has U v := by
  obtain ⟨i,hi,hv⟩ := h; exact ⟨i,by rw [e.len]; omega,(e.preserve _ hi).trans hv⟩
private theorem emit (T : Tape ι) (g : Gate ι) (h : ok T.gates.length g) : ∃ U,Ext T U 1 ∧ Has U (evalGate (fun i=>MvPolynomial.X i) T.val g) := by
  let U := append T g h; have hl : U.gates.length=T.gates.length+1 := by simp [U,append]
  have hv : U.val=T.val++[evalGate (fun i=>MvPolynomial.X i) T.val g] := by simp [U,append,Tape.val,List.foldl_append]
  refine ⟨U,⟨hl,?_⟩,T.gates.length,by omega,?_⟩
  · intro i hi; rw [hv]; unfold List.getD; rw [List.getElem?_append_left (by rwa [T.len])]
  · rw [hv]; unfold List.getD; rw [←T.len,List.getElem?_concat_length]; rfl
private theorem build (e : E ι) (T : Tape ι) : ∃ U, Ext T U e.size ∧ Has U e.val := by
  induction e generalizing T with
  | var v => exact emit T (.input v) trivial
  | zero => simpa [val,size,evalGate] using emit T (.constant 0) trivial
  | add a b ih jh =>
    obtain ⟨U,r,h⟩ := ih T; obtain ⟨V,s,k⟩ := jh U; obtain ⟨i,hi,ei⟩ := s.keep h; obtain ⟨j,hj,ej⟩ := k
    obtain ⟨W,t,hw⟩ := emit V (.add i j) ⟨hi,hj⟩; change Has W (V.val.getD i 0+V.val.getD j 0) at hw; rw [ei,ej] at hw
    exact ⟨W,(r.trans s).trans t,hw⟩
  | mul a b ih jh =>
    obtain ⟨U,r,h⟩ := ih T; obtain ⟨V,s,k⟩ := jh U; obtain ⟨i,hi,ei⟩ := s.keep h; obtain ⟨j,hj,ej⟩ := k
    obtain ⟨W,t,hw⟩ := emit V (.mul i j) ⟨hi,hj⟩; change Has W (V.val.getD i 0*V.val.getD j 0) at hw; rw [ei,ej] at hw
    exact ⟨W,(r.trans s).trans t,hw⟩

theorem compile (e : E ι) : ∃ c : ArithmeticCircuit ι, evalCircuit c (fun i=>MvPolynomial.X i : ι→MvPolynomial ι F2)=e.val ∧ circuitSize c=e.size := by
  let T : Tape ι := ⟨[],by simp⟩; obtain ⟨U,t,i,hi,he⟩ := build e T
  exact ⟨⟨U.gates,i,hi,U.good⟩,he,by simpa [T,circuitSize] using t.len⟩
end E
end P06GroupedStar.FM

-- Source module: GroupedPhysicalStep
noncomputable section
open Classical MvPolynomial
namespace P06GroupedStar.FM
variable {m : ℕ} {b : Fin m→Bool}
abbrev ExprJ (b : Fin m→Bool) := E (jointVariables m b)

def Good (e : ExprJ b) (q : Poly (2*m+1)) (d : ℕ) : Prop := e.val.totalDegree ≤ d ∧
    aeval (zeroPlaceholders m b) e.val = 0 ∧ aeval (substituteGenerators m b) e.val=q

def gen (b : Fin m→Bool) (q : Poly (2*m+1)) (h : q∈originalGenerators m b) : ExprJ b := .var (.inr (Classical.choose (generator_has_placeholder m b q h)))
theorem good_gen (q : Poly (2*m+1)) (h : q∈originalGenerators m b) : Good (gen b q h) q 1 :=
  ⟨generatorPlaceholder_degree m b q h,generatorPlaceholder_zero m b q h,generatorPlaceholder_actual m b q h⟩

theorem good_zero : Good (.zero : ExprJ b) 0 0 := by simp [Good,E.val]
theorem Good.grow {e : ExprJ b} {q i j} (h : Good e q i) (hh : i≤j) : Good e q j := ⟨h.1.trans hh,h.2⟩
theorem Good.plus {e f : ExprJ b} {p q d} (he : Good e p d) (hf : Good f q d) : Good (.add e f) (p+q) d :=
  ⟨(totalDegree_add _ _).trans (max_le he.1 hf.1),by simp [E.val,he.2.1,hf.2.1],by simp [E.val,he.2.2,hf.2.2]⟩
theorem Good.timesVar {e : ExprJ b} {p d} (v : Fin (2*m+1)) (he : Good e p d) : Good (.mul (.var (.inl v)) e) (P06GroupedStar.X v*p) (d+1) := by
  refine ⟨(totalDegree_mul _ _).trans ?_,?_,?_⟩
  · have hd := he.1; have hv := jointSourceVariable_degree m b v; change (jointSourceVariable m b v).totalDegree+e.val.totalDegree ≤ d+1; omega
  · simp [E.val,he.2.1]
  · change aeval _ (jointSourceVariable m b v * e.val)=_; rw [map_mul,jointSourceVariable_actual,he.2.2]

def prefixTarget (i : Fin m) := P06GroupedStar.X (xVar m)*(1+P06GroupedStar.X (pVar m i))

theorem startExpr (i : Fin m) (h : i.val=0 ∨ b i=true) : ∃ e : ExprJ b, Good e (prefixTarget i) 2 ∧ e.size≤20 := by
  let x := P06GroupedStar.X (xVar m); let y := P06GroupedStar.X (yVar m i); let p := P06GroupedStar.X (pVar m i)
  have h1 := firstPrefixClauses_present m b i h
  have ha := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.1); have hb := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.2)
  have hd := ha.plus hb
  have hh := (good_gen _ (branch_mem_generators m b i)).grow (show 1≤2 by decide) |>.plus (hd.timesVar (xVar m))
  rw [firstPrefixIndicatorSum,←firstPrefixStep] at hh
  exact ⟨_,hh,by simp [gen,E.size]⟩

theorem nextExpr (i : Fin m) (h : ¬(i.val=0 ∨ b i=true)) (e : ExprJ b)
    (he : Good e (prefixTarget (⟨i.val-1,by have := i.isLt; omega⟩ : Fin m)) 2) :
    ∃ f : ExprJ b, Good f (prefixTarget i) 2 ∧ f.size≤e.size+20 := by
  let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
  have h1 := laterPrefixClauses_present m b i h
  have ha := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.1)
  have hb := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.2.1)
  have hc := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.2.2.1)
  have hd := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.2.2.2)
  have hdef := ((ha.plus hb).plus hc).plus hd
  have hbr := (good_gen _ (branch_mem_generators m b i)).timesVar (pVar m j)
  have hh := (he.plus hbr).plus (hdef.timesVar (xVar m))
  rw [laterPrefixIndicatorSum] at hh; unfold prefixTarget at hh
  rw [←laterPrefixStep] at hh
  exact ⟨_,hh,by simp [E.size,gen]⟩

end P06GroupedStar.FM

-- Source module: GroupedPhysicalUpper
noncomputable section
open Classical MvPolynomial
namespace P06GroupedStar.FM
variable {m : ℕ} {b : Fin m→Bool}

def ended (b : Fin m→Bool) (k : ℕ) := (blockEnds m b).filter fun i=>i.val<k
def tailTarget (b : Fin m→Bool) (k : ℕ) := P06GroupedStar.X (xVar m)*(1+∏ i∈ended b k, P06GroupedStar.X (pVar m i))

private theorem ended_step (i : Fin m) : ended b (i.val+1) = if i∈blockEnds m b then insert i (ended b i.val) else ended b i.val := by
  ext j; by_cases same : j=i
  · subst j; by_cases he : i∈blockEnds m b <;> simp [ended,he]
  · have ne : j.val≠i.val := fun e=>same (Fin.ext e)
    have order : j ≤ i ↔ j < i := ⟨fun h=>lt_of_le_of_ne h same,le_of_lt⟩
    by_cases he : i∈blockEnds m b <;> simp [ended,same,he,order]
private theorem prev_not_end (i : Fin m) (h : ¬(i.val=0 ∨ b i=true)) :
    (⟨i.val-1,by have := i.isLt; omega⟩ : Fin m) ∉ blockEnds m b := by
  have nz : i.val≠0 := fun e=>h (.inl e)
  have hi : i.val-1+1=i.val := by omega
  simp [blockEnds,hi,i.isLt,show b i≠true from fun p=>h (.inr p)]

def Packed (b : Fin m→Bool) (k : ℕ) := ∃ A H : ExprJ b,
  Good A (tailTarget b k) ((ended b k).card+1) ∧
  (∀ j : Fin m,j.val+1=k→j∉blockEnds m b→Good H (prefixTarget j) 2) ∧
  A.size+H.size ≤ 26*k+2

theorem accumulate (b : Fin m→Bool) (k : ℕ) (hk : k≤m) : Packed b k := by
  induction k with
  | zero =>
    have he : ended b 0=∅ := by simp [ended]
    have ht : tailTarget b 0=0 := by simp [tailTarget,he,CharTwo.add_self_eq_zero]
    exact ⟨.zero,.zero,by rw [ht,he]; exact good_zero.grow (Nat.zero_le _),by intro j hj; omega,by simp [E.size]⟩
  | succ k ih =>
    let i : Fin m := ⟨k,by omega⟩
    obtain ⟨A,H,hA,hH,sz⟩ := ih (by omega)
    have genStep : ∃ F : ExprJ b, Good F (prefixTarget i) 2 ∧ F.size≤H.size+20 := by
      by_cases start : i.val=0 ∨ b i=true
      · obtain ⟨e,he,hs⟩ := startExpr i start; exact ⟨e,he,by omega⟩
      · let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
        have hn : i.val≠0 := fun z=>start (.inl z)
        exact nextExpr i start H (hH j (by change i.val-1+1=i.val; omega) (prev_not_end i start))
    obtain ⟨F,hF,sF⟩ := genStep
    by_cases last : i∈blockEnds m b
    · have hset : ended b (k+1)= insert i (ended b k) := by simpa [i,last] using ended_step (b:=b) i
      have hn : i∉ended b k := by simp [i,ended]
      have hc : (ended b (k+1)).card=(ended b k).card+1 := by rw [hset,Finset.card_insert_of_notMem hn]
      have hs := (hF.grow (show 2≤(ended b k).card+1+1 by omega)).plus (hA.timesVar (pVar m i))
      have eq : prefixTarget i+P06GroupedStar.X (pVar m i)*tailTarget b k=tailTarget b (k+1) := by
        unfold prefixTarget tailTarget; rw [hset,Finset.prod_insert hn]; exact (blockTailTelescope_step ..).symm
      rw [eq,←hc] at hs
      exact ⟨_,.zero,hs,by intro j hj h; have e : j=i := Fin.ext (by change j.val=k; omega); exact (h (e ▸ last)).elim,by simp only [E.size]; omega⟩
    · have hset : ended b (k+1)=ended b k := by simpa [last] using ended_step (b:=b) i
      have eq : tailTarget b (k+1)=tailTarget b k := by simp only [tailTarget,hset]
      exact ⟨A,F,by rw [eq,hset]; exact hA,by intro j hj _; have e : j=i := Fin.ext (by change j.val=k; omega); exact e ▸ hF,by omega⟩

theorem reaches_general (m : ℕ) (b : Fin m→Bool) (shape : BlockShape m b) : ∃ C : certificateCircuit m b,
    circuitIsIPSCertificate m b C ∧ (evalCircuit C (fun i=>MvPolynomial.X i : jointVariables m b→JointPoly m b)).totalDegree ≤ blockCount m b+1 ∧
    circuitSize C ≤ 32*(m+blockCount m b+1) := by
  obtain ⟨hm,hfirst⟩ := shape
  obtain ⟨A,H,ha,_,s⟩ := accumulate b m le_rfl
  have eq : ended b m=blockEnds m b := by ext i; simp [ended,i.isLt]
  have hc : (ended b m).card=blockCount m b := by rw [eq,blockEnds_card_eq_starts b hm hfirst]; rfl
  let u := 1+P06GroupedStar.X (xVar m); let g := groupedFallback m b
  have hU := good_gen _ (unit_mem_generators m b); have hG := good_gen _ (groupFallback_mem_generators m b)
  have hs := ((hU.plus hG).grow (show 1≤(ended b m).card+1 by omega)).plus ha
  have actual : u+g+tailTarget b m=1 := by unfold u g groupedFallback tailTarget blockTailPolynomial; rw [eq]; exact completeGroupedCertificateIdentity _ _
  change Good _ (u+g+tailTarget b m) _ at hs
  rw [actual,hc] at hs
  let e := E.add (E.add (gen b u (unit_mem_generators m b)) (gen b g (groupFallback_mem_generators m b))) A
  have he : Good e 1 (blockCount m b+1) := hs
  obtain ⟨C,ev,csize⟩ := E.compile e
  refine ⟨C,?_,?_,?_⟩
  · unfold circuitIsIPSCertificate; rw [ev]; exact he.2
  · rw [ev]; exact he.1
  · rw [csize]; simp only [e,E.size,gen]; omega

end P06GroupedStar.FM

-- Source module: ShortcutGood
noncomputable section
open Classical P06GroupedStar.FM MvPolynomial

namespace P06GroupedStar.Shortcut

abbrev SGExpr (m : ℕ) (b : Fin m → Bool) (S : Finset (Fin m)) := FM.E (V m b S)

def SG {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)}
    (e : SGExpr m b S) (q : Poly (2*m+1)) (d : ℕ) : Prop :=
  e.val.totalDegree ≤ d ∧
    (aeval (zeroAt m b S) e.val = 0 ∧ aeval (actualAt m b S) e.val = q) ∧
    SourceLinear e.val

theorem sgZero {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)} :
    SG (.zero : SGExpr m b S) 0 0 := by
  refine ⟨?_, ?_, SourceLinear.zero⟩
  · simp [FM.E.val]
  · constructor <;> simp [FM.E.val]

theorem sgGrow {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)}
    {e : SGExpr m b S} {q : Poly (2*m+1)} {d d' : ℕ}
    (h : SG e q d) (hle : d ≤ d') : SG e q d' :=
  ⟨h.1.trans hle, h.2⟩

theorem sgPlus {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)}
    {e f : SGExpr m b S} {p q : Poly (2*m+1)} {d : ℕ}
    (h1 : SG e p d) (h2 : SG f q d) : SG (.add e f) (p+q) d := by
  refine ⟨(totalDegree_add _ _).trans (max_le h1.1 h2.1), ?_, ?_⟩
  · constructor
    · simp [FM.E.val, h1.2.1.1, h2.2.1.1]
    · simp [FM.E.val, h1.2.1.2, h2.2.1.2]
  · exact SourceLinear.add h1.2.2 h2.2.2

theorem sgTimes {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)}
    (v : Fin (2*m+1)) {e : SGExpr m b S} {q : Poly (2*m+1)} {d : ℕ}
    (h : SG e q d) :
    SG (.mul (.var (.inl (.inl v))) e) (P06GroupedStar.X v*q) (d+1) := by
  refine ⟨(totalDegree_mul _ _).trans ?_, ?_, ?_⟩
  · change (MvPolynomial.X (.inl (.inl v)) : JP m b S).totalDegree + e.val.totalDegree ≤ d+1
    have hv : (MvPolynomial.X (.inl (.inl v)) : JP m b S).totalDegree ≤ 1 := by simp
    have hd : e.val.totalDegree ≤ d := h.1
    omega
  · constructor
    · simp [FM.E.val, h.2.1.1]
    · simp only [FM.E.val, map_mul, MvPolynomial.aeval_X, actualAt, substituteGenerators]
      rw [h.2.1.2]
  · exact SourceLinear.mulSource v h.2.2

theorem sgOriginal {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)}
    (q : Poly (2*m+1)) (hq : q ∈ originalGenerators m b) :
    ∃ e : SGExpr m b S, SG e q 1 ∧ e.size=1 := by
  let g := Classical.choose (generator_has_placeholder m b q hq)
  have hg := Classical.choose_spec (generator_has_placeholder m b q hq)
  let e : SGExpr m b S := .var (.inl (.inr g))
  refine ⟨e, ?_, ?_⟩
  · refine ⟨?_, ?_, SourceLinear.old g⟩
    · change (MvPolynomial.X (.inl (.inr g)) : JP m b S).totalDegree ≤ 1
      exact (MvPolynomial.totalDegree_X _).le
    · constructor
      · change aeval (zeroAt m b S)
          (MvPolynomial.X (Sum.inl (Sum.inr g))) = 0
        simp [zeroAt, zeroPlaceholders]
      · change aeval (actualAt m b S)
          (MvPolynomial.X (Sum.inl (Sum.inr g))) = q
        simp only [MvPolynomial.aeval_X, actualAt, substituteGenerators]
        exact hg
  · simp [e, FM.E.size]

theorem sgShortcut {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)}
    (a : {i : Fin m // i ∈ S}) :
    SG (.var (.inr a) : SGExpr m b S) (FM.prefixTarget a.val) 1 := by
  refine ⟨?_, ?_, SourceLinear.extra a⟩
  · simp [FM.E.val]
  · constructor
    · simp [FM.E.val, zeroAt]
    · simp [FM.E.val, actualAt, FM.prefixTarget, P06GroupedStar.Shortcut.actualAt]

theorem sgStart {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)}
    (i : Fin m) (h : i.val=0 ∨ b i=true) :
    ∃ e : SGExpr m b S, SG e (FM.prefixTarget i) 2 ∧ e.size≤20 := by
  have h1 := firstPrefixClauses_present m b i h
  obtain ⟨a,ha,sa⟩ := sgOriginal (S:=S) _ (prefixClause_mem_generators _ _ _ _ h1.1)
  obtain ⟨bb,hb,sb⟩ := sgOriginal (S:=S) _ (prefixClause_mem_generators _ _ _ _ h1.2)
  have hd := sgPlus ha hb
  obtain ⟨br,hbr,sbr⟩ := sgOriginal (S:=S) _ (branch_mem_generators m b i)
  have hh := sgPlus (sgGrow hbr (show 1≤2 by decide)) (sgTimes (xVar m) hd)
  rw [firstPrefixIndicatorSum,←firstPrefixStep] at hh
  refine ⟨_, hh, ?_⟩
  simp [FM.E.size, sa, sb, sbr]

theorem sgNext {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)}
    (i : Fin m) (h : ¬(i.val=0 ∨ b i=true)) (e : SGExpr m b S)
    (he : SG e (FM.prefixTarget (⟨i.val-1,by have:=i.isLt; omega⟩ : Fin m)) 2) :
    ∃ f : SGExpr m b S, SG f (FM.prefixTarget i) 2 ∧ f.size≤e.size+20 := by
  let j : Fin m := ⟨i.val-1,by have:=i.isLt; omega⟩
  have h1 := laterPrefixClauses_present m b i h
  obtain ⟨a,ha,sa⟩ := sgOriginal (S:=S) _ (prefixClause_mem_generators _ _ _ _ h1.1)
  obtain ⟨bb,hb,sb⟩ := sgOriginal (S:=S) _ (prefixClause_mem_generators _ _ _ _ h1.2.1)
  obtain ⟨c,hc,sc⟩ := sgOriginal (S:=S) _ (prefixClause_mem_generators _ _ _ _ h1.2.2.1)
  obtain ⟨d,hd,sd⟩ := sgOriginal (S:=S) _ (prefixClause_mem_generators _ _ _ _ h1.2.2.2)
  have hdef := sgPlus (sgPlus (sgPlus ha hb) hc) hd
  obtain ⟨br,hbr,sbr⟩ := sgOriginal (S:=S) _ (branch_mem_generators m b i)
  have hbranch := sgTimes (pVar m j) hbr
  have hh := sgPlus (sgPlus he hbranch) (sgTimes (xVar m) hdef)
  rw [laterPrefixIndicatorSum] at hh
  unfold FM.prefixTarget at hh
  rw [←laterPrefixStep] at hh
  refine ⟨_, hh, ?_⟩
  simp [FM.E.size, sa, sb, sc, sd, sbr]

end P06GroupedStar.Shortcut
end

-- Source module: ShortcutUpper
namespace P06GroupedStar.Shortcut
noncomputable section
open Classical MvPolynomial
variable {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)}

/-- The distinguished end is already paid for, even if the physical scan has
not yet reached it.  A later visit never introduces a second copy. -/
private def seeded (b : Fin m → Bool) (a : Fin m) (r : ℕ) : Finset (Fin m) :=
  insert a (FM.ended b r)
private def seedTarget (b : Fin m → Bool) (a : Fin m) (r : ℕ) : Poly (2*m+1) :=
  P06GroupedStar.X (xVar m) * (1 + ∏ j ∈ seeded b a r, P06GroupedStar.X (pVar m j))

private theorem seedStep (b : Fin m → Bool) (a i : Fin m) :
    seeded b a (i.val+1) = if i ∈ blockEnds m b ∧ i ≠ a then
      insert i (seeded b a i.val) else seeded b a i.val := by
  classical
  have substep : FM.ended b (i.val+1) = if i ∈ blockEnds m b then
      insert i (FM.ended b i.val) else FM.ended b i.val := by
    ext j; by_cases same : j=i
    · subst j; by_cases he : i∈blockEnds m b <;> simp [FM.ended,he]
    · have order : j ≤ i ↔ j < i := ⟨fun h=>lt_of_le_of_ne h same,le_of_lt⟩
      by_cases he : i∈blockEnds m b <;> simp [FM.ended,same,he,order]
  unfold seeded; rw [substep]
  by_cases he : i ∈ blockEnds m b
  · by_cases eq : i=a
    · subst a; simp [he]
    · simp [he,eq,Finset.insert_comm]
  · simp [he]

private theorem predecessorOpen (i : Fin m) (h : ¬(i.val=0 ∨ b i=true)) :
    (⟨i.val-1,by have := i.isLt; omega⟩ : Fin m) ∉ blockEnds m b := by
  have nz : i.val≠0 := fun e=>h (.inl e)
  have hi : i.val-1+1=i.val := by omega
  simp [blockEnds,hi,i.isLt,show b i≠true from fun p=>h (.inr p)]

private def State (b : Fin m → Bool) (S : Finset (Fin m)) (a : {i : Fin m // i ∈ S}) (r : ℕ) : Prop :=
  ∃ A H : SGExpr m b S, SG A (seedTarget b a.val r) (seeded b a.val r).card ∧
    (∀ j : Fin m, j.val+1=r → j∉blockEnds m b → SG H (FM.prefixTarget j) 2) ∧
    A.size + H.size ≤ 26*r+2

private theorem scan (b : Fin m → Bool) (S : Finset (Fin m)) (a : {i : Fin m // i ∈ S})
    (r : ℕ) (hr : r ≤ m) : State b S a r := by
  classical
  induction r with
  | zero =>
    have hz : FM.ended b 0=∅ := by simp [FM.ended]
    refine ⟨.var (.inr a),.zero,?_,by intro j hj; omega,by simp [FM.E.size]⟩
    simpa [seedTarget,seeded,hz,FM.prefixTarget] using (sgShortcut (b:=b) a)
  | succ r ih =>
    let i : Fin m := ⟨r,by omega⟩
    obtain ⟨A,H,hA,hH,sz⟩ := ih (by omega)
    have step : ∃ F : SGExpr m b S, SG F (FM.prefixTarget i) 2 ∧ F.size ≤ H.size+20 := by
      by_cases start : i.val=0 ∨ b i=true
      · obtain ⟨F,hF,hsize⟩ := sgStart (S:=S) i start
        exact ⟨F,hF,by omega⟩
      · let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
        have hn : i.val≠0 := fun e=>start (.inl e)
        exact sgNext i start H (hH j (by change i.val-1+1=r; change r≠0 at hn; change r-1+1=r; omega) (predecessorOpen i start))
    obtain ⟨F,hF,sF⟩ := step
    by_cases active : i ∈ blockEnds m b ∧ i ≠ a.val
    · have hset : seeded b a.val (r+1) = insert i (seeded b a.val r) := by simpa only [if_pos active] using seedStep b a.val i
      have fresh : i ∉ seeded b a.val r := by simp [seeded,FM.ended,active.2,i]
      have hc : (seeded b a.val (r+1)).card = (seeded b a.val r).card+1 := by rw [hset,Finset.card_insert_of_notMem fresh]
      have alive : (seeded b a.val r).Nonempty := ⟨a.val,Finset.mem_insert_self ..⟩
      have positive := Finset.card_pos.mpr alive
      have lhs := sgGrow hF (show 2 ≤ (seeded b a.val r).card+1 by omega)
      have hs := sgPlus lhs (sgTimes (pVar m i) hA)
      have eq : FM.prefixTarget i + P06GroupedStar.X (pVar m i) * seedTarget b a.val r = seedTarget b a.val (r+1) := by
        unfold FM.prefixTarget seedTarget; rw [hset,Finset.prod_insert fresh]; exact (blockTailTelescope_step ..).symm
      rw [eq,←hc] at hs
      refine ⟨_,.zero,hs,?_,?_⟩
      · intro j hj h; have e : j=i := Fin.ext (by change j.val=r; omega); exact (h (e ▸ active.1)).elim
      · simp only [FM.E.size]; omega
    · have hset : seeded b a.val (r+1) = seeded b a.val r := by simpa only [if_neg active] using seedStep b a.val i
      have eq : seedTarget b a.val (r+1) = seedTarget b a.val r := by simp only [seedTarget,hset]
      refine ⟨A,F,by rw [eq,hset]; exact hA,?_,by omega⟩
      intro j hj _; have e : j=i := Fin.ext (by change j.val=r; omega); exact e ▸ hF

/-- The construction uses just one selected shortcut; the other available
placeholders need not occur.  The constant counts input gates as well. -/
theorem upper : ∃ A : ℕ, ∀ (m : ℕ) (b : Fin m → Bool) (S : Finset (Fin m)),
    BlockShape m b → S ⊆ blockEnds m b → S.Nonempty →
    ∃ c : ArithmeticCircuit (V m b S), let p : JP m b S := evalCircuit c MvPolynomial.X
      ; Certificate p ∧ SourceLinear p ∧ p.totalDegree ≤ blockCount m b ∧ circuitSize c ≤ A*(m+1) := by
  classical
  refine ⟨32,?_⟩; intro m b S shape hS hne
  obtain ⟨j,hj⟩ := hne; let a : {i : Fin m // i ∈ S} := ⟨j,hj⟩
  obtain ⟨hm,hfirst⟩ := shape
  obtain ⟨A,H,hA,_,sz⟩ := scan b S a m le_rfl
  have allEnds : FM.ended b m=blockEnds m b := by ext i; simp [FM.ended,i.isLt]
  have finals : seeded b a.val m=blockEnds m b := by simpa only [seeded,allEnds] using (Finset.insert_eq_of_mem (hS hj))
  have count : (seeded b a.val m).card=blockCount m b := by rw [finals,blockEnds_card_eq_starts b hm hfirst]; rfl
  have positive : 0<(seeded b a.val m).card := Finset.card_pos.mpr ⟨a.val,Finset.mem_insert_self ..⟩
  let u := 1+P06GroupedStar.X (xVar m); let g := groupedFallback m b
  obtain ⟨eu,hu,su⟩ := sgOriginal (S:=S) u (unit_mem_generators m b)
  obtain ⟨eg,hg,sg⟩ := sgOriginal (S:=S) g (groupFallback_mem_generators m b)
  have ps := sgPlus (sgGrow (sgPlus hu hg) positive) hA
  have actual : u+g+seedTarget b a.val m=1 := by
    unfold u g groupedFallback seedTarget blockTailPolynomial; rw [finals]; exact completeGroupedCertificateIdentity _ _
  rw [actual,count] at ps
  obtain ⟨c,ev,size⟩ := FM.E.compile (FM.E.add (.add eu eg) A)
  refine ⟨c,?_⟩; dsimp only; rw [ev]
  exact ⟨ps.2.1,ps.2.2,ps.1,by rw [size]; simp only [FM.E.size,su,sg]; omega⟩
end
end P06GroupedStar.Shortcut

-- Source module: ShortcutLower
namespace P06GroupedStar.Shortcut
noncomputable section
open Classical MvPolynomial

/-- Restrict both the original variables and the selected block shortcuts to
    the block-index cube. -/
def shortcutCubeSubstitution {m : ℕ} (b : Fin m → Bool)
    (hm : 0 < m) (hfirst : b ⟨0, hm⟩ = true)
    (S : Finset (Fin m)) (_hS : S ⊆ blockEnds m b) :
    V m b S → Poly (blockCount m b)
  | .inl v => groupedCubeFormalSubstitution b hm hfirst v
  | .inr i => 1 + X (positionBlock b hm hfirst i.1)

theorem shortcutCubeSubstitution_degree {m : ℕ} (b : Fin m → Bool)
    (hm : 0 < m) (hfirst : b ⟨0, hm⟩ = true)
    (S : Finset (Fin m)) (hS : S ⊆ blockEnds m b)
    (v : V m b S) :
    (shortcutCubeSubstitution b hm hfirst S hS v).totalDegree ≤ 1 := by
  cases v with
  | inl v => exact groupedCubeFormalSubstitution_degree b hm hfirst v
  | inr i => exact groupedCube_one_add_X_degree _

private theorem eval_aeval_shortcut {m : ℕ} (b : Fin m → Bool)
    (hm : 0 < m) (hfirst : b ⟨0, hm⟩ = true)
    (S : Finset (Fin m)) (hS : S ⊆ blockEnds m b)
    (q : Fin (blockCount m b) → F2) (p : JP m b S) :
    eval q (aeval (shortcutCubeSubstitution b hm hfirst S hS) p) =
      eval₂ (RingHom.id F2)
        (fun v => eval q (shortcutCubeSubstitution b hm hfirst S hS v)) p := by
  change eval q (eval₂ C (shortcutCubeSubstitution b hm hfirst S hS) p) = _
  rw [eval₂_comp_left]
  have hcoeff : (eval q).comp C = RingHom.id F2 := by
    ext a
    simp
  rw [hcoeff]
  rfl

private theorem shortcutCube_zeroPoint {m : ℕ} (b : Fin m → Bool)
    (hm : 0 < m) (hfirst : b ⟨0, hm⟩ = true)
    (S : Finset (Fin m)) (hS : S ⊆ blockEnds m b)
    (q : Fin (blockCount m b) → F2) (hq : ∀ j, q j = 1)
    (v : V m b S) :
    eval q (shortcutCubeSubstitution b hm hfirst S hS v) =
      eval (groupedCubeSource b hm hfirst q) (zeroAt m b S v) := by
  cases v with
  | inl v =>
      cases v with
      | inl z =>
          simp only [shortcutCubeSubstitution, groupedCubeFormalSubstitution,
            zeroAt, zeroPlaceholders]
          rw [groupedCubeSourcePoly_eval]
          simp only [X, MvPolynomial.eval_X]
      | inr j =>
          simpa [shortcutCubeSubstitution, zeroAt, groupedCubeFormalSubstitution,
            zeroPlaceholders] using
            groupedCubePlaceholderPoly_one_eval b hm hfirst q hq j
  | inr i =>
      simp [shortcutCubeSubstitution, zeroAt, MvPolynomial.eval_add,
        MvPolynomial.eval_X, X, hq, ZModModule.add_self]
private theorem shortcutCube_actualPoint {m : ℕ} (b : Fin m → Bool)
    (hm : 0 < m) (hfirst : b ⟨0, hm⟩ = true)
    (S : Finset (Fin m)) (hS : S ⊆ blockEnds m b)
    (q : Fin (blockCount m b) → F2)
    (j : Fin (blockCount m b)) (hq : q j = 0)
    (v : V m b S) :
    eval q (shortcutCubeSubstitution b hm hfirst S hS v) =
      eval (groupedCubeSource b hm hfirst q) (actualAt m b S v) := by
  cases v with
  | inl v =>
      cases v with
      | inl z =>
          simp only [shortcutCubeSubstitution, groupedCubeFormalSubstitution,
            actualAt, substituteGenerators]
          rw [groupedCubeSourcePoly_eval]
          simp only [X, MvPolynomial.eval_X]
      | inr k =>
          simpa [shortcutCubeSubstitution, actualAt, groupedCubeFormalSubstitution,
            substituteGenerators] using
            groupedCubePlaceholderPoly_actual_eval b hm hfirst q j hq k
  | inr i =>
      simp [shortcutCubeSubstitution, actualAt, groupedCubeSource_x,
        groupedCubeSource_p, X]

/-- Any certificate using selected block-end shortcuts has degree at least the
    number of blocks. -/
theorem lower (m : ℕ) (b : Fin m → Bool) (S : Finset (Fin m))
    (shape : BlockShape m b) (hS : S ⊆ blockEnds m b)
    (p : JP m b S) (hp : Certificate p) :
    blockCount m b ≤ p.totalDegree := by
  rcases shape with ⟨hm, hfirst⟩
  classical
  have hmem : (⟨0, hm⟩ : Fin m) ∈ blockStarts m b := by
    simp [blockStarts, hfirst]
  have hk : 1 ≤ blockCount m b :=
    Finset.one_le_card.mpr ⟨⟨0, hm⟩, hmem⟩
  by_contra hdegree
  let H := aeval (shortcutCubeSubstitution b hm hfirst S hS) p
  have hH : H.totalDegree < blockCount m b := by
    dsimp [H]
    have hle := groupedCube_aeval_degree_le
      (shortcutCubeSubstitution b hm hfirst S hS)
      (shortcutCubeSubstitution_degree b hm hfirst S hS) p
    omega
  have hzero := cube_sum_zero_of_totalDegree_lt H hH
  have hsum :
      (∑ q : Fin (blockCount m b) → F2, eval₂ (RingHom.id F2) q H) =
        ∑ q : Fin (blockCount m b) → F2,
          if ∀ j, q j = 1 then (0 : F2) else 1 := by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hall : ∀ j, q j = 1
    · simp only [if_pos hall]
      change eval q (aeval (shortcutCubeSubstitution b hm hfirst S hS) p) = 0
      rw [eval_aeval_shortcut]
      have hfun : (fun v : V m b S => eval q
          (shortcutCubeSubstitution b hm hfirst S hS v)) =
          (fun v => eval (groupedCubeSource b hm hfirst q) (zeroAt m b S v)) := by
        funext v
        exact shortcutCube_zeroPoint b hm hfirst S hS q hall v
      rw [hfun]
      have hz := congrArg (eval (groupedCubeSource b hm hfirst q)) hp.1
      change eval (groupedCubeSource b hm hfirst q)
          (eval₂ C (zeroAt m b S) p) = _ at hz
      rw [eval₂_comp_left] at hz
      have hc : (eval (groupedCubeSource b hm hfirst q)).comp C = RingHom.id F2 := by
        ext a
        simp
      rw [hc] at hz
      change eval₂ (RingHom.id F2)
        (eval (groupedCubeSource b hm hfirst q) ∘ zeroAt m b S) p =
          eval (groupedCubeSource b hm hfirst q) 0
      exact hz
    · obtain ⟨j, hj⟩ := not_forall.mp hall
      have hj0 : q j = 0 := by
        have hb (z : F2) : z = 0 ∨ z = 1 := by
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hb (q j) with h | h
        · exact h
        · exact False.elim (hj h)
      simp only [if_neg hall]
      change eval q (aeval (shortcutCubeSubstitution b hm hfirst S hS) p) = 1
      rw [eval_aeval_shortcut]
      have hfun : (fun v : V m b S => eval q
          (shortcutCubeSubstitution b hm hfirst S hS v)) =
          (fun v => eval (groupedCubeSource b hm hfirst q) (actualAt m b S v)) := by
        funext v
        exact shortcutCube_actualPoint b hm hfirst S hS q j hj0 v
      rw [hfun]
      have hz := congrArg (eval (groupedCubeSource b hm hfirst q)) hp.2
      change eval (groupedCubeSource b hm hfirst q)
          (eval₂ C (actualAt m b S) p) = _ at hz
      rw [eval₂_comp_left] at hz
      have hc : (eval (groupedCubeSource b hm hfirst q)).comp C = RingHom.id F2 := by
        ext a
        simp
      rw [hc] at hz
      have h1 : eval (groupedCubeSource b hm hfirst q) 1 = 1 := by simp
      rw [← h1]
      change eval₂ (RingHom.id F2)
        (eval (groupedCubeSource b hm hfirst q) ∘ actualAt m b S) p =
          eval (groupedCubeSource b hm hfirst q) 1
      exact hz
  have hone := cube_sum_except_one (blockCount m b) hk
  rw [hsum, hone] at hzero
  exact one_ne_zero hzero

end
end P06GroupedStar.Shortcut

-- Source module: ShortcutFinal
/-- A fresh independent placeholder for one arbitrary block implication is
already enough. More available placeholders cannot invalidate the lower bound. -/
theorem solution : P06GroupedStar.Shortcut.ExactTarget := by
  obtain ⟨A, hA⟩ := P06GroupedStar.Shortcut.upper
  refine ⟨A, ?_⟩
  intro m b S shape ends nonempty
  have lb := P06GroupedStar.Shortcut.lower m b S shape ends
  obtain ⟨c, cert, lin, hi, size⟩ := hA m b S shape ends nonempty
  exact ⟨lb, c, cert, lin, le_antisymm hi (lb _ cert), size⟩

#print axioms solution
