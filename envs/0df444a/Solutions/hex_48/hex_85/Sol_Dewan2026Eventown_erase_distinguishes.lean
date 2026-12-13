-- Prove2me | solution 1 for Dewan2026Eventown.erase_distinguishes
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T16:53:18.589187+00:00
-- url     : https://prove2.me/submissions/421c8872-b02f-4a49-9614-fecef8322c45

import Mathlib
import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
set_option autoImplicit false

open Finset

namespace Dewan2026Eventown



/-- Counting traces: if `S` distinguishes `F`, then `|F| ≤ 2^{|S|}`. -/
theorem card_le_of_distinguishes {n : ℕ} {F : Finset (Finset (Fin n))} {S : Finset (Fin n)}
    (h : Distinguishes F S) : F.card ≤ 2 ^ S.card := by
  rw [← card_powerset]
  exact card_le_card_of_injOn (fun A => A ∩ S)
    (fun A _ => by simp)
    (fun A hA B hB hAB => h A hA B hB hAB)

/-- The whole ground set `[n]` distinguishes every family. -/
theorem distinguishes_univ {n : ℕ} (F : Finset (Finset (Fin n))) : Distinguishes F univ := by
  intro A _ B _ h
  simpa using h

/-- An inclusion-minimal distinguishing set exists. -/
theorem exists_minDistinguishing {n : ℕ} (F : Finset (Finset (Fin n))) :
    ∃ S, IsMinDistinguishing F S := by
  classical
  obtain ⟨S, hS, hmin⟩ := exists_min_image ((univ : Finset (Finset (Fin n))).filter
    (fun S => Distinguishes F S)) card ⟨univ, by simpa using distinguishes_univ F⟩
  refine ⟨S, (mem_filter.mp hS).2, fun S' hS' hd => ?_⟩
  have := hmin S' (mem_filter.mpr ⟨mem_univ _, hd⟩)
  have := card_lt_card hS'
  omega

/-- `|C ∩ (A △ B)| + 2|C ∩ A ∩ B| = |C ∩ A| + |C ∩ B|`. -/
theorem card_inter_symmDiff {n : ℕ} (A B C : Finset (Fin n)) :
    (C ∩ symmDiff A B).card + 2 * (C ∩ A ∩ B).card = (C ∩ A).card + (C ∩ B).card := by
  have dj : ∀ X Y Z : Finset (Fin n), (∀ x ∈ X, x ∈ Y → False) → Z = X ∪ Y →
      Z.card = X.card + Y.card := by
    intro X Y Z hXY hZ
    rw [hZ, card_union_of_disjoint (disjoint_left.mpr fun x hx hy => hXY x hx hy)]
  have e1 := dj (C ∩ A ∩ B) (C ∩ (A \ B)) (C ∩ A) (by intro x hx hy; simp at hx hy; tauto)
    (by ext x; simp; tauto)
  have e2 := dj (C ∩ A ∩ B) (C ∩ (B \ A)) (C ∩ B) (by intro x hx hy; simp at hx hy; tauto)
    (by ext x; simp; tauto)
  have e3 := dj (C ∩ (A \ B)) (C ∩ (B \ A)) (C ∩ symmDiff A B)
    (by intro x hx hy; simp at hx hy; tauto) (by ext x; simp [Finset.mem_symmDiff]; tauto)
  omega

/-- In an Eventown family, every member meets `A △ B` (for `A, B ∈ F`) in an even number of
elements. -/
theorem even_inter_symmDiff {n : ℕ} {F : Finset (Finset (Fin n))} (hF : IsEventown F)
    {A B C : Finset (Fin n)} (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) :
    Even (C ∩ symmDiff A B).card := by
  have h := card_inter_symmDiff A B C
  obtain ⟨r, hr⟩ := hF C hC A hA
  obtain ⟨s, hs⟩ := hF C hC B hB
  exact ⟨r + s - (C ∩ A ∩ B).card, by omega⟩

/-- The "differ by one" step: if `C` and `C'` agree on `D \ {x}` and both meet `D` evenly, then
they agree at `x`. -/
theorem mem_iff_of_even {n : ℕ} {C C' D : Finset (Fin n)} {x : Fin n} (hx : x ∈ D)
    (hC : Even (C ∩ D).card) (hC' : Even (C' ∩ D).card) (h : C ∩ D.erase x = C' ∩ D.erase x) :
    x ∈ C ↔ x ∈ C' := by
  have key : ∀ E : Finset (Fin n), (E ∩ D).card = (E ∩ D.erase x).card + if x ∈ E then 1 else 0 := by
    intro E
    by_cases hE : x ∈ E
    · rw [if_pos hE, show E ∩ D = insert x (E ∩ D.erase x) by
        ext y; simp only [mem_insert, mem_inter, mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; by_cases hy : y = x
          · exact Or.inl hy
          · exact Or.inr ⟨h1, hy, h2⟩
        · rintro (rfl | ⟨h1, -, h2⟩)
          · exact ⟨hE, hx⟩
          · exact ⟨h1, h2⟩]
      rw [card_insert_of_notMem (by simp)]
    · rw [if_neg hE, show E ∩ D = E ∩ D.erase x by
        ext y; simp only [mem_inter, mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun hy => hE (hy ▸ h1), h2⟩
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩]
      simp
  have k1 := key C
  have k2 := key C'
  rw [h] at k1
  obtain ⟨r, hr⟩ := hC
  obtain ⟨s, hs⟩ := hC'
  constructor
  · intro hxC
    by_contra hxC'
    rw [if_pos hxC] at k1; rw [if_neg hxC'] at k2
    omega
  · intro hxC'
    by_contra hxC
    rw [if_neg hxC] at k1; rw [if_pos hxC'] at k2
    omega

/-- Removing a point `x` of a set `D ⊆ S` that every member meets evenly keeps `S` distinguishing. -/
theorem erase_distinguishes_arch {n : ℕ} {F : Finset (Finset (Fin n))} {S D : Finset (Fin n)}
    {x : Fin n} (hS : Distinguishes F S) (hDS : D ⊆ S) (hx : x ∈ D)
    (hD : ∀ C ∈ F, Even (C ∩ D).card) : Distinguishes F (S.erase x) := by
  intro C hC C' hC' h
  apply hS C hC C' hC'
  have hDe : C ∩ D.erase x = C' ∩ D.erase x := by
    ext y
    have := congrArg (y ∈ ·) h
    simp only [mem_inter, mem_erase, eq_iff_iff] at this ⊢
    constructor
    · rintro ⟨h1, hyx, hyD⟩; exact ⟨(this.mp ⟨h1, hyx, hDS hyD⟩).1, hyx, hyD⟩
    · rintro ⟨h1, hyx, hyD⟩; exact ⟨(this.mpr ⟨h1, hyx, hDS hyD⟩).1, hyx, hyD⟩
  have hxx := mem_iff_of_even hx (hD C hC) (hD C' hC') hDe
  ext y
  have := congrArg (y ∈ ·) h
  simp only [mem_inter, mem_erase, eq_iff_iff] at this ⊢
  by_cases hyx : y = x
  · subst hyx; rw [hxx]
  · constructor
    · rintro ⟨h1, h2⟩; exact ⟨(this.mp ⟨h1, hyx, h2⟩).1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(this.mpr ⟨h1, hyx, h2⟩).1, h2⟩

/-- If `A` and `B` have the same trace on `Sᶜ`, then `A △ B ⊆ S`. -/
theorem symmDiff_subset_of_inter_compl {n : ℕ} {A B S : Finset (Fin n)}
    (h : A ∩ Sᶜ = B ∩ Sᶜ) : symmDiff A B ⊆ S := by
  intro y hy
  by_contra hyS
  have := congrArg (y ∈ ·) h
  simp only [mem_inter, mem_compl, eq_iff_iff] at this
  rw [Finset.mem_symmDiff] at hy
  rcases hy with ⟨hA, hB⟩ | ⟨hB, hA⟩
  · exact hB (this.mp ⟨hA, hyS⟩).1
  · exact hA (this.mpr ⟨hB, hyS⟩).1

/-- The key claim of the proof: the complement of an inclusion-minimal distinguishing set of an
Eventown family also distinguishes it. -/
theorem compl_distinguishes {n : ℕ} {F : Finset (Finset (Fin n))} (hF : IsEventown F)
    {S : Finset (Fin n)} (hS : IsMinDistinguishing F S) : Distinguishes F Sᶜ := by
  intro A hA B hB h
  by_contra hAB
  have hDS := symmDiff_subset_of_inter_compl h
  obtain ⟨x, hx⟩ : (symmDiff A B).Nonempty := Finset.symmDiff_nonempty.mpr hAB
  have hd := erase_distinguishes_arch hS.1 hDS hx (fun C hC => even_inter_symmDiff hF hA hB hC)
  exact hS.2 _ (erase_ssubset (hDS hx)) hd

/-- `min(a, n - a) ≤ ⌊n/2⌋`, in the form: `a ≤ n/2` or `n - a ≤ n/2`. -/
theorem min_card_le_half (n a : ℕ) : a ≤ n / 2 ∨ n - a ≤ n / 2 := by omega

/-- **Eventown theorem** (Berlekamp 1969; combinatorial proof by Dewan): an Eventown family of
subsets of `[n]` has at most `2^{⌊n/2⌋}` members. -/
theorem eventown_bound {n : ℕ} {F : Finset (Finset (Fin n))} (hF : IsEventown F) :
    F.card ≤ 2 ^ (n / 2) := by
  obtain ⟨S, hS⟩ := exists_minDistinguishing F
  have h1 := card_le_of_distinguishes hS.1
  have h2 := card_le_of_distinguishes (compl_distinguishes hF hS)
  rw [card_compl, Fintype.card_fin] at h2
  rcases min_card_le_half n S.card with h | h
  · exact h1.trans (Nat.pow_le_pow_right (by norm_num) h)
  · exact h2.trans (Nat.pow_le_pow_right (by norm_num) h)




/-- The pair `{2i, 2i+1}` inside `[n]`, for `i < ⌊n/2⌋`. -/
theorem pair_lt {n : ℕ} (i : Fin (n / 2)) : 2 * i.val + 1 < n := by
  have := i.isLt
  omega

/-- Membership in `pairUnion`. -/
theorem mem_pairUnion {n : ℕ} {I : Finset (Fin (n / 2))} {x : Fin n} :
    x ∈ pairUnion n I ↔ ∃ i ∈ I, x.val / 2 = i.val := by
  simp [pairUnion]

/-- `pairUnion` turns intersections into intersections. -/
theorem pairUnion_inter {n : ℕ} (I J : Finset (Fin (n / 2))) :
    pairUnion n I ∩ pairUnion n J = pairUnion n (I ∩ J) := by
  ext x
  simp only [mem_inter, mem_pairUnion]
  constructor
  · rintro ⟨⟨i, hi, hxi⟩, ⟨j, hj, hxj⟩⟩
    have : i = j := Fin.ext (by omega)
    subst this
    exact ⟨i, ⟨hi, hj⟩, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    exact ⟨⟨i, hi.1, hxi⟩, ⟨i, hi.2, hxi⟩⟩

/-- `|pairUnion I| = 2|I|`: the union of `|I|` disjoint pairs. -/
theorem card_pairUnion {n : ℕ} (I : Finset (Fin (n / 2))) : (pairUnion n I).card = 2 * I.card := by
  have hpu : pairUnion n I = I.biUnion
      (fun i => {⟨2 * i.val, by have := pair_lt i; omega⟩, ⟨2 * i.val + 1, pair_lt i⟩}) := by
    ext x
    simp only [mem_pairUnion, mem_biUnion, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, hi, hxi⟩
      refine ⟨i, hi, ?_⟩
      rcases Nat.even_or_odd x.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; exact Fin.ext (by simp; omega)
      · right; exact Fin.ext (by simp; omega)
    · rintro ⟨i, hi, hx | hx⟩
      · exact ⟨i, hi, by rw [hx]; simp⟩
      · exact ⟨i, hi, by rw [hx]; simp; omega⟩
  rw [hpu, card_biUnion]
  · rw [sum_const_nat (m := 2) (fun i _ => ?_)]
    · ring
    · rw [card_pair]
      intro h
      have := congrArg Fin.val h
      simp at this
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx hx'
    apply hij
    apply Fin.ext
    rcases hx with rfl | rfl <;> rcases hx' with h | h <;>
      · have := congrArg Fin.val h; simp at this; omega

/-- `pairUnion` is injective, so the construction has `2^{⌊n/2⌋}` distinct members. -/
theorem pairUnion_injective (n : ℕ) : Function.Injective (pairUnion n) := by
  intro I J h
  ext i
  have key : ∀ I J : Finset (Fin (n / 2)), pairUnion n I = pairUnion n J → i ∈ I → i ∈ J := by
    intro I J h hi
    have hx : (⟨2 * i.val, by have := pair_lt i; omega⟩ : Fin n) ∈ pairUnion n I :=
      mem_pairUnion.mpr ⟨i, hi, by simp⟩
    rw [h, mem_pairUnion] at hx
    obtain ⟨j, hj, hji⟩ := hx
    have : j = i := Fin.ext (by simp at hji; omega)
    exact this ▸ hj
  exact ⟨key I J h, key J I h.symm⟩

/-- The construction is an Eventown family. -/
theorem pairFamily_isEventown (n : ℕ) : IsEventown (pairFamily n) := by
  intro A hA B hB
  obtain ⟨I, -, rfl⟩ := mem_image.mp hA
  obtain ⟨J, -, rfl⟩ := mem_image.mp hB
  rw [pairUnion_inter, card_pairUnion]
  exact even_two_mul _

/-- The construction has exactly `2^{⌊n/2⌋}` members. -/
theorem card_pairFamily (n : ℕ) : (pairFamily n).card = 2 ^ (n / 2) := by
  rw [pairFamily, card_image_of_injective _ (pairUnion_injective n), card_univ,
    Fintype.card_finset, Fintype.card_fin]

/-- **Sharpness**: for every `n` there is an Eventown family of subsets of `[n]` with exactly
`2^{⌊n/2⌋}` members. -/
theorem eventown_sharp (n : ℕ) : ∃ F : Finset (Finset (Fin n)), IsEventown F ∧ F.card = 2 ^ (n / 2) :=
  ⟨pairFamily n, pairFamily_isEventown n, card_pairFamily n⟩

end Dewan2026Eventown



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Dewan2026Eventown in
theorem solution {n : ℕ} {F : Finset (Finset (Fin n))} {S D : Finset (Fin n)}
    {x : Fin n} (hS : Distinguishes F S) (hDS : D ⊆ S) (hx : x ∈ D)
    (hD : ∀ C ∈ F, Even (C ∩ D).card) : Distinguishes F (S.erase x) := by
  apply Dewan2026Eventown.erase_distinguishes_arch <;> assumption
