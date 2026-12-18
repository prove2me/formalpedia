-- Prove2me | solution 1 for Prove2MeFanTringaliPowerLengths.same_spectrum_both_monoids
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:21:35.731473+00:00
-- url     : https://prove2.me/submissions/9ad1b77d-2238-439d-ac51-c4643bbdac30

import Definitions.hex_95.hex_fb.Def_Prove2MeFanTringaliPowerLengths

/-
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted from https://github.com/1337isnot1337/solved-conjectures
(commit 523f5e19c44cc03b583527c1ba16bd55fa7207d7), files:
lean/Conjectures/FanTringaliBasic.lean, lean/Conjectures/FanTringaliGadget.lean, lean/Conjectures/FanTringaliProducts.lean, lean/Conjectures/FanTringaliCoordinates.lean, lean/Conjectures/FanTringaliSlices.lean, lean/Conjectures/FanTringaliStack.lean, lean/Conjectures/FanTringaliGraph.lean, lean/Conjectures/FanTringaliFactorizations.lean, lean/Conjectures/FanTringaliGraphLengths.lean, lean/Conjectures/FanTringaliBlocks.lean, lean/Conjectures/FanTringaliRadix.lean, lean/Conjectures/FanTringaliRadixTransfer.lean, lean/Conjectures/FanTringaliNatural.lean, lean/Conjectures/FanTringaliMonoidBasic.lean, lean/Conjectures/FanTringaliMonoidNormalization.lean, lean/Conjectures/FanTringaliMonoidTransfer.lean, lean/Conjectures/FanTringaliMonoid.lean.
Changes: files concatenated (module headers removed), toolchain fixes, bridge to platform definitions.
-/

-- Compatibility lemmas for names removed from the current toolchain.
theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := dif_neg h

-- from Conjectures.FanTringaliBasic.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: finite-set foundations

This file follows the Boolean-box argument in
`results/fan-tringali-power-monoid-lengths/PROOF.md`, Sections 1–2.
The conjecture is due to Yushuang Fan and Salvatore Tringali, *Power monoids:
A bridge between factorization theory and arithmetic combinatorics* (2018), §5.
These foundational lemmas alone do not establish the conjecture.

`Atom` is the literal atom predicate for the reduced finitary additive power
monoid: its elements are finite sets containing zero, and its operation is the
pointwise sumset. `Lengths` counts finite lists of such atoms.
-/

open scoped Pointwise

namespace FanTringali

set_option maxHeartbeats 2000000

section Reduced

variable {α : Type*} [DecidableEq α] [AddMonoid α]

/-- An atom of the reduced finitary additive power monoid. -/
def Atom (A : Finset α) : Prop :=
  0 ∈ A ∧ A ≠ 0 ∧
    ∀ B C : Finset α, 0 ∈ B → 0 ∈ C → B + C = A → B = 0 ∨ C = 0

/-- All lengths of atomic factorizations, using the actual finite-set sum. -/
def Lengths (A : Finset α) : Set ℕ :=
  {n | ∃ L : List (Finset α), (∀ B ∈ L, Atom B) ∧ L.sum = A ∧ L.length = n}

theorem left_subset_sum {A B : Finset α} (hB : 0 ∈ B) : A ⊆ A + B := by
  intro x hx
  exact Finset.mem_add.mpr ⟨x, hx, 0, hB, add_zero x⟩

theorem right_subset_sum {A B : Finset α} (hA : 0 ∈ A) : B ⊆ A + B := by
  intro x hx
  exact Finset.mem_add.mpr ⟨0, hA, x, hx, zero_add x⟩

theorem zero_mem_sum {A B : Finset α} (hA : 0 ∈ A) (hB : 0 ∈ B) :
    0 ∈ A + B := by
  simpa using Finset.add_mem_add hA hB

theorem zero_mem_list_sum {L : List (Finset α)} (hL : ∀ A ∈ L, 0 ∈ A) :
    0 ∈ L.sum := by
  induction L with
  | nil => simp
  | cons A L ih =>
    simp only [List.sum_cons]
    exact zero_mem_sum (hL A (by simp)) (ih fun B hB => hL B (by simp [hB]))

end Reduced

section Boxes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Boolean box on the axes in `J`, with every other coordinate zero. -/
def box (J : Finset ι) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i => if i ∈ J then {0, 1} else {0}

theorem mem_box {J : Finset ι} {x : ι → ℕ} :
    x ∈ box J ↔ (∀ i, x i ≤ 1) ∧ (∀ i, i ∉ J → x i = 0) := by
  simp only [box, Fintype.mem_piFinset]
  constructor
  · intro h
    constructor
    · intro i
      have hi := h i
      split_ifs at hi with hij
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        omega
      · have hxi : x i = 0 := Finset.mem_singleton.mp hi
        omega
    · intro i hi
      simpa [hi] using h i
  · rintro ⟨h₁, h₀⟩ i
    split_ifs with hi
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      have := h₁ i
      omega
    · simpa only [Finset.mem_singleton] using h₀ i hi

theorem zero_mem_box (J : Finset ι) : 0 ∈ box J :=
  mem_box.mpr ⟨fun _ => by simp, fun _ _ => rfl⟩

@[simp] theorem box_empty : box (∅ : Finset ι) = 0 := by
  ext x
  constructor
  · intro hx
    apply Finset.mem_zero.mpr
    funext i
    exact (mem_box.mp hx).2 i (by simp)
  · intro hx
    have hx₀ := Finset.mem_zero.mp hx
    simpa only [hx₀] using zero_mem_box (∅ : Finset ι)

theorem box_mono {J K : Finset ι} (hJK : J ⊆ K) : box J ⊆ box K := by
  intro x hx
  obtain ⟨h₁, h₀⟩ := mem_box.mp hx
  exact mem_box.mpr ⟨h₁, fun i hi => h₀ i (fun hij => hi (hJK hij))⟩

/-- The coordinate unit vector. -/
def axis (i : ι) : ι → ℕ := fun j => if j = i then 1 else 0

omit [Fintype ι] in
@[simp] theorem axis_self (i : ι) : axis i i = 1 := by simp [axis]

omit [Fintype ι] in
@[simp] theorem axis_other {i j : ι} (h : j ≠ i) : axis i j = 0 := by
  simp [axis, h]

theorem axis_mem_box {i : ι} {J : Finset ι} (hi : i ∈ J) : axis i ∈ box J := by
  apply mem_box.mpr
  constructor
  · intro j
    simp only [axis]
    split_ifs <;> omega
  · intro j hj
    exact axis_other (fun hji => hj (hji.symm ▸ hi))

theorem box_injective : Function.Injective (box (ι := ι)) := by
  intro J K h
  apply Finset.Subset.antisymm
  · intro i hi
    have hx : axis i ∈ box K := h ▸ axis_mem_box hi
    by_contra hni
    have := (mem_box.mp hx).2 i hni
    simp at this
  · intro i hi
    have hx : axis i ∈ box J := h.symm ▸ axis_mem_box hi
    by_contra hni
    have := (mem_box.mp hx).2 i hni
    simp at this

@[simp] theorem box_eq_zero {J : Finset ι} : box J = 0 ↔ J = ∅ := by
  rw [← box_empty]
  exact box_injective.eq_iff

theorem box_add {J K : Finset ι} (hJK : Disjoint J K) :
    box J + box K = box (J ∪ K) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨hx₁, hx₀⟩ := mem_box.mp hx
    obtain ⟨hy₁, hy₀⟩ := mem_box.mp hy
    apply mem_box.mpr
    constructor
    · intro i
      change x i + y i ≤ 1
      by_cases hi : i ∈ J
      · have hyi := hy₀ i (Finset.disjoint_left.mp hJK hi)
        have hxi := hx₁ i
        omega
      · have hxi := hx₀ i hi
        have hyi := hy₁ i
        omega
    · intro i hi
      have hiJ : i ∉ J := fun h => hi (Finset.mem_union_left K h)
      have hiK : i ∉ K := fun h => hi (Finset.mem_union_right J h)
      change x i + y i = 0
      rw [hx₀ i hiJ, hy₀ i hiK, add_zero]
  · intro hz
    obtain ⟨hz₁, hz₀⟩ := mem_box.mp hz
    let x : ι → ℕ := fun i => if i ∈ J then z i else 0
    let y : ι → ℕ := fun i => if i ∈ J then 0 else z i
    have hx : x ∈ box J := by
      apply mem_box.mpr
      constructor
      · intro i
        dsimp [x]
        split_ifs <;> first | exact hz₁ i | omega
      · intro i hi
        simp [x, hi]
    have hy : y ∈ box K := by
      apply mem_box.mpr
      constructor
      · intro i
        dsimp [y]
        split_ifs <;> first | exact hz₁ i | omega
      · intro i hiK
        dsimp [y]
        split_ifs with hiJ
        · rfl
        · exact hz₀ i (by simp [hiJ, hiK])
    refine Finset.mem_add.mpr ⟨x, hx, y, hy, ?_⟩
    funext i
    dsimp [x, y]
    split_ifs <;> simp

theorem box_singleton (i : ι) : box {i} = {0, axis i} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx₁, hx₀⟩ := mem_box.mp hx
    have hxi := hx₁ i
    have hcases : x i = 0 ∨ x i = 1 := by omega
    rcases hcases with hi | hi
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      left
      funext j
      by_cases hji : j = i
      · simpa [hji] using hi
      · exact hx₀ j (by simpa)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right
      funext j
      by_cases hji : j = i
      · simpa [hji] using hi
      · rw [axis_other hji]
        exact hx₀ j (by simpa)
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_box _
    · exact axis_mem_box (by simp)

/-- Every reduced factor of a Boolean box is itself a coordinate box.
The other factor occupies exactly the complementary axes. -/
theorem factors_of_box {A B : Finset (ι → ℕ)} {U : Finset ι}
    (hA : 0 ∈ A) (hB : 0 ∈ B) (hAB : A + B = box U) :
    ∃ J : Finset ι, J ⊆ U ∧ A = box J ∧ B = box (U \ J) := by
  let J : Finset ι := Finset.univ.filter fun i => ∃ x ∈ A, x i = 1
  have hJA : ∀ i, i ∈ J ↔ ∃ x ∈ A, x i = 1 := by
    intro i
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
  have hAsub : A ⊆ box U := by
    rw [← hAB]
    exact left_subset_sum (A := A) (B := B) hB
  have hBsub : B ⊆ box U := by
    rw [← hAB]
    exact right_subset_sum (A := A) (B := B) hA
  have hJU : J ⊆ U := by
    intro i hi
    obtain ⟨x, hx, hxi⟩ := (hJA i).mp hi
    by_contra hni
    have := (mem_box.mp (hAsub hx)).2 i hni
    omega
  have hAoff : ∀ x ∈ A, ∀ i, i ∉ J → x i = 0 := by
    intro x hx i hi
    have hx₁ := (mem_box.mp (hAsub hx)).1 i
    have hxne : x i ≠ 1 := fun heq => hi ((hJA i).mpr ⟨x, hx, heq⟩)
    omega
  have hBon : ∀ y ∈ B, ∀ i ∈ J, y i = 0 := by
    intro y hy i hi
    obtain ⟨x, hx, hxi⟩ := (hJA i).mp hi
    have hxy : x + y ∈ box U := by
      rw [← hAB]
      exact Finset.add_mem_add hx hy
    have hle := (mem_box.mp hxy).1 i
    change x i + y i ≤ 1 at hle
    omega
  have hAe : A = box J := by
    apply Finset.Subset.antisymm
    · intro x hx
      exact mem_box.mpr ⟨(mem_box.mp (hAsub hx)).1, hAoff x hx⟩
    · intro z hz
      have hzU := box_mono hJU hz
      rw [← hAB] at hzU
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp hzU
      have hxz : x = z := by
        funext i
        have heq := congrFun hxy i
        change x i + y i = z i at heq
        by_cases hi : i ∈ J
        · have := hBon y hy i hi
          omega
        · have hx₀ := hAoff x hx i hi
          have hz₀ := (mem_box.mp hz).2 i hi
          omega
      simpa only [hxz] using hx
  have hBe : B = box (U \ J) := by
    apply Finset.Subset.antisymm
    · intro y hy
      refine mem_box.mpr ⟨(mem_box.mp (hBsub hy)).1, ?_⟩
      intro i hi
      by_cases hiU : i ∈ U
      · have hiJ : i ∈ J := by simpa [Finset.mem_sdiff, hiU] using hi
        exact hBon y hy i hiJ
      · exact (mem_box.mp (hBsub hy)).2 i hiU
    · intro z hz
      have hzU := box_mono (Finset.sdiff_subset : U \ J ⊆ U) hz
      rw [← hAB] at hzU
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp hzU
      have hyz : y = z := by
        funext i
        have heq := congrFun hxy i
        change x i + y i = z i at heq
        by_cases hi : i ∈ J
        · have hz₀ := (mem_box.mp hz).2 i (by simp [hi])
          omega
        · have hx₀ := hAoff x hx i hi
          omega
      simpa only [hyz] using hy
  exact ⟨J, hJU, hAe, hBe⟩

theorem atom_box_singleton (i : ι) : Atom (box {i}) := by
  refine ⟨zero_mem_box _, by simp, ?_⟩
  intro A B hA hB hAB
  obtain ⟨J, hJ, rfl, rfl⟩ := factors_of_box hA hB hAB
  rcases Finset.subset_singleton_iff.mp hJ with rfl | rfl
  · exact Or.inl box_empty
  · exact Or.inr (by simp)

theorem atom_box_iff_singleton {J : Finset ι} :
    Atom (box J) ↔ ∃ i, J = {i} := by
  constructor
  · intro hJ
    have hne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hJ.2.1 (by simp [h]))
    obtain ⟨i, hi⟩ := hne
    have hsum : box {i} + box (J.erase i) = box J := by
      rw [box_add (by simp)]
      rw [Finset.singleton_union, Finset.insert_erase hi]
    have hsplit := hJ.2.2 (box {i}) (box (J.erase i)) (zero_mem_box _) (zero_mem_box _) hsum
    rcases hsplit with himpossible | herase
    · simp at himpossible
    · have he := box_eq_zero.mp herase
      refine ⟨i, ?_⟩
      rw [← Finset.insert_erase hi, he, Finset.insert_empty]
  · rintro ⟨i, rfl⟩
    exact atom_box_singleton i

theorem atomic_factorization_box_length {L : List (Finset (ι → ℕ))} {U : Finset ι}
    (hL : ∀ A ∈ L, Atom A) (hSum : L.sum = box U) : L.length = U.card := by
  induction L generalizing U with
  | nil =>
    have hU : U = ∅ := box_eq_zero.mp (by simpa using hSum.symm)
    simp [hU]
  | cons A L ih =>
    have hA := hL A (by simp)
    have hTail : ∀ B ∈ L, Atom B := fun B hB => hL B (by simp [hB])
    have hB := zero_mem_list_sum (fun B hB => (hTail B hB).1)
    have hAB : A + L.sum = box U := by simpa only [List.sum_cons] using hSum
    obtain ⟨J, hJU, hAJ, hBJ⟩ := factors_of_box hA.1 hB hAB
    obtain ⟨i, hJi⟩ := atom_box_iff_singleton.mp (hAJ ▸ hA)
    have hi : i ∈ U := hJU (by simp [hJi])
    have hlen := ih hTail hBJ
    rw [hJi, Finset.sdiff_singleton_eq_erase] at hlen
    simpa [List.length_cons, hlen] using Finset.card_erase_add_one hi

end Boxes

end FanTringali
-- from Conjectures.FanTringaliGadget.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: the local gadget

The nine points and their two unique domino quotients are the gadget in
Section 1 of `results/fan-tringali-power-monoid-lengths/PROOF.md`.
Every finite search below is an ordinary kernel-checked `decide` proof.
The quantified uniqueness statements concern all finite subsets of `ℕ × ℕ`;
the powerset reduction is justified by the zero element of the divisor.
This module is a component of the general construction, not a formalization
of the full conjecture on its own.
-/

open scoped Pointwise

namespace FanTringali

section Quotients

variable {α : Type*} [DecidableEq α] [AddMonoid α]

/-- All possible finite quotients of `X` by `T`, when `T` contains zero. -/
def quotients (X T : Finset α) : Finset (Finset α) :=
  X.powerset.filter fun D => D + T = X

theorem mem_quotients {X T D : Finset α} (hT : 0 ∈ T) :
    D ∈ quotients X T ↔ D + T = X := by
  simp only [quotients, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rw [← h]
    exact left_subset_sum (A := D) (B := T) hT

theorem quotient_unique {X T D₀ : Finset α} (hT : 0 ∈ T)
    (h : quotients X T = {D₀}) {D : Finset α} (hD : D + T = X) : D = D₀ := by
  have hmem := (mem_quotients hT).mpr hD
  simpa only [h, Finset.mem_singleton] using hmem

theorem quotient_impossible {X T : Finset α} (hT : 0 ∈ T)
    (h : quotients X T = ∅) (D : Finset α) : D + T ≠ X := by
  intro hD
  have hmem := (mem_quotients hT).mpr hD
  simp only [h, Finset.notMem_empty] at hmem

end Quotients

namespace Gadget

def points : Finset (ℕ × ℕ) :=
  {(2, 0), (3, 0), (1, 1), (2, 1), (3, 1), (0, 2), (1, 2), (0, 3), (1, 3)}

def horizontal : Finset (ℕ × ℕ) := {0, (1, 0)}

def vertical : Finset (ℕ × ℕ) := {0, (0, 1)}

def square : Finset (ℕ × ℕ) := horizontal + vertical

def horizontalQuotient : Finset (ℕ × ℕ) := {(2, 0), (1, 1), (2, 1), (0, 2), (0, 3)}

def verticalQuotient : Finset (ℕ × ℕ) := {(0, 2), (1, 1), (1, 2), (2, 0), (3, 0)}

theorem horizontal_eq : horizontalQuotient + horizontal = points := by decide

theorem vertical_eq : verticalQuotient + vertical = points := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem horizontal_quotients : quotients points horizontal = {horizontalQuotient} := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem vertical_quotients : quotients points vertical = {verticalQuotient} := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem square_quotients : quotients points square = ∅ := by decide

theorem horizontal_unique {D : Finset (ℕ × ℕ)}
    (hD : D + horizontal = points) : D = horizontalQuotient :=
  quotient_unique (by decide) horizontal_quotients hD

theorem vertical_unique {D : Finset (ℕ × ℕ)}
    (hD : D + vertical = points) : D = verticalQuotient :=
  quotient_unique (by decide) vertical_quotients hD

theorem square_impossible (D : Finset (ℕ × ℕ)) : D + square ≠ points :=
  quotient_impossible (by decide) square_quotients D

end Gadget

end FanTringali
-- from Conjectures.FanTringaliProducts.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: product quotients

Unique finite-set quotients can be combined across independent coordinates.
This supplies the general-dimensional product step in the recorded graph gadget.
-/

open scoped Pointwise

namespace FanTringali

section UniqueQuotients

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable [AddCommMonoid α] [AddCommMonoid β]

/-- A finite sumset quotient that is unique even without requiring the quotient
to contain zero. This stronger statement is needed on upper marker slices. -/
structure UniqueQuotient (X T Q : Finset α) : Prop where
  sum_eq : Q + T = X
  unique : ∀ D : Finset α, D + T = X → D = Q

theorem uniqueQuotient_zero (X : Finset α) : UniqueQuotient X 0 X :=
  ⟨add_zero X, fun D hD => by simpa only [add_zero] using hD⟩

theorem UniqueQuotient.map {X T Q : Finset α} (h : UniqueQuotient X T Q)
    (e : α ≃+ β) : UniqueQuotient (X.image e) (T.image e) (Q.image e) := by
  constructor
  · rw [← Finset.image_add e, h.sum_eq]
  · intro D hD
    have hback : D.image e.symm + T = X := by
      have hh := congrArg (Finset.image e.symm) hD
      simpa only [Finset.image_add e.symm, Finset.image_image,
        Function.comp_def, e.symm_apply_apply, Finset.image_id'] using hh
    have hbackQ := h.unique (D.image e.symm) hback
    have hh := congrArg (Finset.image e) hbackQ
    simpa only [Finset.image_image, Function.comp_def, e.apply_symm_apply,
      Finset.image_id'] using hh

/-- The horizontal fiber through `y` of a finite set of pairs. -/
def fiber (C : Finset (α × β)) (y : β) : Finset α :=
  (C.filter fun p => p.2 = y).image Prod.fst

omit [AddCommMonoid α] [AddCommMonoid β] in
@[simp] theorem mem_fiber {C : Finset (α × β)} {x : α} {y : β} :
    x ∈ fiber C y ↔ (x, y) ∈ C := by
  simp only [fiber, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hC, hv⟩, hu⟩
    dsimp at hv hu
    subst u v
    exact hC
  · intro h
    exact ⟨(x, y), ⟨h, rfl⟩, rfl⟩

omit [AddCommMonoid α] [AddCommMonoid β] in
theorem fiber_product {X : Finset α} {Y : Finset β} {y : β} (hy : y ∈ Y) :
    fiber (X ×ˢ Y) y = X := by
  ext x
  simp [hy]

theorem fiber_add_horizontal (C : Finset (α × β)) (T : Finset α) (y : β) :
    fiber (C + T ×ˢ (0 : Finset β)) y = fiber C y + T := by
  ext x
  constructor
  · intro hx
    have hx' := mem_fiber.mp hx
    obtain ⟨⟨a, b⟩, hab, ⟨t, s⟩, hts, heq⟩ := Finset.mem_add.mp hx'
    obtain ⟨ht, hs⟩ := Finset.mem_product.mp hts
    have hs₀ : s = 0 := Finset.mem_zero.mp hs
    subst s
    have hby : b = y := by simpa using congrArg Prod.snd heq
    subst b
    exact Finset.mem_add.mpr ⟨a, mem_fiber.mpr hab, t, ht,
      by simpa using congrArg Prod.fst heq⟩
  · intro hx
    obtain ⟨a, ha, t, ht, hat⟩ := Finset.mem_add.mp hx
    apply mem_fiber.mpr
    refine Finset.mem_add.mpr ⟨(a, y), mem_fiber.mp ha, (t, 0),
      Finset.mem_product.mpr ⟨ht, Finset.zero_mem_zero⟩, ?_⟩
    ext <;> simp [hat]

theorem uniqueQuotient_horizontal {X T Q : Finset α} {Y : Finset β}
    (h : UniqueQuotient X T Q) (hT : 0 ∈ T) {C : Finset (α × β)}
    (hC : C + T ×ˢ (0 : Finset β) = X ×ˢ Y) : C = Q ×ˢ Y := by
  have hfib : ∀ y ∈ Y, fiber C y = Q := by
    intro y hy
    apply h.unique
    rw [← fiber_add_horizontal C T y, hC, fiber_product hy]
  ext ⟨x, y⟩
  constructor
  · intro hxy
    have hxy' : (x, y) ∈ X ×ˢ Y := by
      rw [← hC]
      exact left_subset_sum (A := C) (B := T ×ˢ (0 : Finset β))
        (Finset.mem_product.mpr ⟨hT, Finset.zero_mem_zero⟩) hxy
    have hy := (Finset.mem_product.mp hxy').2
    apply Finset.mem_product.mpr
    refine ⟨?_, hy⟩
    rw [← hfib y hy]
    exact mem_fiber.mpr hxy
  · intro hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    apply mem_fiber.mp
    rw [hfib y hy]
    exact hx

theorem UniqueQuotient.product {X T Q : Finset α} {Y S R : Finset β}
    (hX : UniqueQuotient X T Q) (hY : UniqueQuotient Y S R)
    (hT : 0 ∈ T) (hS : 0 ∈ S) :
    UniqueQuotient (X ×ˢ Y) (T ×ˢ S) (Q ×ˢ R) := by
  constructor
  · rw [Finset.product_add_product_comm, hX.sum_eq, hY.sum_eq]
  · intro C hC
    have hStep : (C + (0 : Finset α) ×ˢ S) + T ×ˢ (0 : Finset β) = X ×ˢ Y := by
      rw [add_assoc, Finset.product_add_product_comm, zero_add, add_zero]
      exact hC
    have hFirst : C + (0 : Finset α) ×ˢ S = Q ×ˢ Y :=
      uniqueQuotient_horizontal hX hT hStep
    have hSwap : C.image Prod.swap + S ×ˢ (0 : Finset α) = Y ×ˢ Q := by
      have hh := congrArg (Finset.image (AddEquiv.prodComm : α × β ≃+ β × α)) hFirst
      rw [Finset.image_add (AddEquiv.prodComm : α × β ≃+ β × α)] at hh
      simpa only [AddEquiv.coe_prodComm, Finset.image_swap_product] using hh
    have hSecond : C.image Prod.swap = R ×ˢ Q :=
      uniqueQuotient_horizontal hY hS hSwap
    apply Finset.image_injective Prod.swap_injective
    simpa only [Finset.image_swap_product] using hSecond

end UniqueQuotients

section LatticeQuotients

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem zero_mem_of_zero_mem_add {A B : Finset (ι → ℕ)} (h : 0 ∈ A + B) :
    0 ∈ A ∧ 0 ∈ B := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp h
  have ha₀ : a = 0 := by
    funext i
    have hi := congrFun hab i
    change a i + b i = 0 at hi
    change a i = 0
    omega
  have hb₀ : b = 0 := by
    funext i
    have hi := congrFun hab i
    change a i + b i = 0 at hi
    change b i = 0
    omega
  exact ⟨ha₀ ▸ ha, hb₀ ▸ hb⟩

theorem uniqueQuotient_box {U J : Finset ι} (hJU : J ⊆ U) :
    UniqueQuotient (box U) (box J) (box (U \ J)) := by
  constructor
  · rw [box_add (J := U \ J) (K := J) disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset hJU]
  · intro D hD
    have h₀ : 0 ∈ D + box J := by rw [hD]; exact zero_mem_box U
    have hD₀ := (zero_mem_of_zero_mem_add h₀).1
    obtain ⟨K, _, hK, hD'⟩ := factors_of_box (zero_mem_box J) hD₀
      (by simpa only [add_comm (box J) D] using hD)
    have hKJ : K = J := box_injective hK.symm
    simpa only [hKJ] using hD'

end LatticeQuotients

namespace Gadget

theorem horizontal_uniqueQuotient : UniqueQuotient points horizontal horizontalQuotient :=
  ⟨horizontal_eq, fun _ => horizontal_unique⟩

theorem vertical_uniqueQuotient : UniqueQuotient points vertical verticalQuotient :=
  ⟨vertical_eq, fun _ => vertical_unique⟩

end Gadget

end FanTringali
-- from Conjectures.FanTringaliCoordinates.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: independent coordinates

The two gadget coordinates are separated from all remaining Boolean coordinates
by an additive equivalence. This realizes the upper slices of the graph
construction and proves their exact divisor obstruction.
-/

open scoped Pointwise

namespace FanTringali

section SplitCoordinates

variable {ι : Type*} [DecidableEq ι]

abbrev Remaining (a b : ι) := {i : ι // i ≠ a ∧ i ≠ b}

/-- Separate two distinct coordinates from all the other coordinates. -/
def twoSplit (a b : ι) (hab : a ≠ b) :
    (ι → ℕ) ≃+ ((ℕ × ℕ) × (Remaining a b → ℕ)) where
  toFun x := ((x a, x b), fun i => x i.1)
  invFun p i := if ha : i = a then p.1.1 else if hb : i = b then p.1.2 else p.2 ⟨i, ha, hb⟩
  left_inv x := by
    funext i
    dsimp only
    split_ifs with ha hb
    · simp only [ha]
    · simp only [hb]
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · simp
      · simp [Ne.symm hab]
    · funext i
      simp [i.property.1, i.property.2]
  map_add' _ _ := rfl

@[simp] theorem twoSplit_apply (a b : ι) (hab : a ≠ b) (x : ι → ℕ) :
    twoSplit a b hab x = ((x a, x b), fun i => x i.1) := rfl

@[simp] theorem twoSplit_symm_a (a b : ι) (hab : a ≠ b)
    (p : (ℕ × ℕ) × (Remaining a b → ℕ)) : (twoSplit a b hab).symm p a = p.1.1 := by
  simp [twoSplit]

@[simp] theorem twoSplit_symm_b (a b : ι) (hab : a ≠ b)
    (p : (ℕ × ℕ) × (Remaining a b → ℕ)) : (twoSplit a b hab).symm p b = p.1.2 := by
  simp [twoSplit, Ne.symm hab]

@[simp] theorem twoSplit_symm_other (a b : ι) (hab : a ≠ b)
    (p : (ℕ × ℕ) × (Remaining a b → ℕ)) (i : Remaining a b) :
    (twoSplit a b hab).symm p i.1 = p.2 i := by
  simp [twoSplit, i.property.1, i.property.2]

end SplitCoordinates

section Slabs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def remainingAxes (a b : ι) (J : Finset ι) : Finset (Remaining a b) :=
  Finset.univ.filter fun i => i.1 ∈ J

@[simp] theorem mem_remainingAxes {a b : ι} {J : Finset ι} {i : Remaining a b} :
    i ∈ remainingAxes a b J ↔ i.1 ∈ J := by simp [remainingAxes]

def twoBox (a b : ι) (J : Finset ι) : Finset (ℕ × ℕ) :=
  (if a ∈ J then {0, 1} else {0}) ×ˢ (if b ∈ J then {0, 1} else {0})

omit [Fintype ι] in
theorem mem_twoBox {a b : ι} {J : Finset ι} {p : ℕ × ℕ} :
    p ∈ twoBox a b J ↔ p.1 ≤ 1 ∧ p.2 ≤ 1 ∧
      (a ∉ J → p.1 = 0) ∧ (b ∉ J → p.2 = 0) := by
  simp only [twoBox, Finset.mem_product]
  by_cases ha : a ∈ J <;> by_cases hb : b ∈ J <;>
    simp [ha, hb] <;> omega

omit [Fintype ι] in
theorem zero_mem_twoBox (a b : ι) (J : Finset ι) : 0 ∈ twoBox a b J := by
  exact mem_twoBox.mpr ⟨by decide, by decide, fun _ => rfl, fun _ => rfl⟩

theorem image_box_twoSplit (a b : ι) (hab : a ≠ b) (J : Finset ι) :
    (box J).image (twoSplit a b hab) = twoBox a b J ×ˢ box (remainingAxes a b J) := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx₁, hx₀⟩ := mem_box.mp hx
    apply Finset.mem_product.mpr
    constructor
    · exact mem_twoBox.mpr ⟨hx₁ a, hx₁ b, hx₀ a, hx₀ b⟩
    · apply mem_box.mpr
      constructor
      · exact fun i => hx₁ i.1
      · intro i hi
        exact hx₀ i.1 (by simpa only [mem_remainingAxes] using hi)
  · intro hp
    obtain ⟨hp₂, hpRest⟩ := Finset.mem_product.mp hp
    obtain ⟨ha₁, hb₁, ha₀, hb₀⟩ := mem_twoBox.mp hp₂
    obtain ⟨hRest₁, hRest₀⟩ := mem_box.mp hpRest
    refine Finset.mem_image.mpr ⟨(twoSplit a b hab).symm p, ?_,
      (twoSplit a b hab).apply_symm_apply p⟩
    apply mem_box.mpr
    constructor
    · intro i
      by_cases hia : i = a
      · subst i
        simpa only [twoSplit_symm_a] using ha₁
      · by_cases hib : i = b
        · subst i
          simpa only [twoSplit_symm_b] using hb₁
        · simpa [twoSplit, hia, hib] using hRest₁ ⟨i, hia, hib⟩
    · intro i hi
      by_cases hia : i = a
      · subst i
        simpa only [twoSplit_symm_a] using ha₀ hi
      · by_cases hib : i = b
        · subst i
          simpa only [twoSplit_symm_b] using hb₀ hi
        · simpa [twoSplit, hia, hib] using
            hRest₀ ⟨i, hia, hib⟩ (by simpa only [mem_remainingAxes] using hi)

/-- A copy of the nine-point gadget in coordinates `a,b`, with independent
Boolean values in every other coordinate. -/
def slab (a b : ι) (hab : a ≠ b) : Finset (ι → ℕ) :=
  (Gadget.points ×ˢ box (Finset.univ : Finset (Remaining a b))).image (twoSplit a b hab).symm

theorem image_slab_twoSplit (a b : ι) (hab : a ≠ b) :
    (slab a b hab).image (twoSplit a b hab) =
      Gadget.points ×ˢ box (Finset.univ : Finset (Remaining a b)) := by
  simp only [slab, Finset.image_image, Function.comp_def,
    AddEquiv.apply_symm_apply, Finset.image_id']

theorem slab_nonempty (a b : ι) (hab : a ≠ b) : (slab a b hab).Nonempty := by
  apply Finset.Nonempty.image
  exact Finset.Nonempty.product ⟨(2, 0), by decide⟩ ⟨0, zero_mem_box _⟩

omit [Fintype ι] in
theorem twoBox_neither {a b : ι} {J : Finset ι} (ha : a ∉ J) (hb : b ∉ J) :
    twoBox a b J = 0 := by simp [twoBox, ha, hb, Finset.singleton_zero]

omit [Fintype ι] in
theorem twoBox_left {a b : ι} {J : Finset ι} (ha : a ∈ J) (hb : b ∉ J) :
    twoBox a b J = Gadget.horizontal := by
  ext p
  simp [twoBox, ha, hb, Gadget.horizontal, Prod.ext_iff]

omit [Fintype ι] in
theorem twoBox_right {a b : ι} {J : Finset ι} (ha : a ∉ J) (hb : b ∈ J) :
    twoBox a b J = Gadget.vertical := by
  ext p
  simp [twoBox, ha, hb, Gadget.vertical, Prod.ext_iff]

omit [Fintype ι] in
theorem twoBox_both {a b : ι} {J : Finset ι} (ha : a ∈ J) (hb : b ∈ J) :
    twoBox a b J = Gadget.square := by
  have h : ({0, 1} : Finset ℕ) ×ˢ ({0, 1} : Finset ℕ) = Gadget.square := by decide
  simpa [twoBox, ha, hb] using h

theorem slab_uniqueQuotient {a b : ι} (hab : a ≠ b) (J : Finset ι)
    (hnot : ¬(a ∈ J ∧ b ∈ J)) :
    ∃ Q : Finset (ι → ℕ), UniqueQuotient (slab a b hab) (box J) Q := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (ℕ × ℕ), UniqueQuotient Gadget.points (twoBox a b J) Q := by
    by_cases ha : a ∈ J
    · have hb : b ∉ J := fun hb => hnot ⟨ha, hb⟩
      refine ⟨Gadget.horizontalQuotient, ?_⟩
      rw [twoBox_left ha hb]
      exact Gadget.horizontal_uniqueQuotient
    · by_cases hb : b ∈ J
      · refine ⟨Gadget.verticalQuotient, ?_⟩
        rw [twoBox_right ha hb]
        exact Gadget.vertical_uniqueQuotient
      · refine ⟨Gadget.points, ?_⟩
        rw [twoBox_neither ha hb]
        exact uniqueQuotient_zero _
  have hRest := uniqueQuotient_box (U := (Finset.univ : Finset (Remaining a b)))
    (J := remainingAxes a b J) (Finset.subset_univ _)
  have hProd := hQ.product hRest (zero_mem_twoBox a b J) (zero_mem_box _)
  have hMap := hProd.map (twoSplit a b hab).symm
  have hDiv : (twoBox a b J ×ˢ box (remainingAxes a b J)).image (twoSplit a b hab).symm =
      box J := by
    rw [← image_box_twoSplit a b hab J]
    simp only [Finset.image_image, Function.comp_def, AddEquiv.symm_apply_apply,
      Finset.image_id']
  rw [hDiv] at hMap
  exact ⟨_, hMap⟩

theorem slab_no_quotient_both {a b : ι} (hab : a ≠ b) (J : Finset ι)
    (ha : a ∈ J) (hb : b ∈ J) (D : Finset (ι → ℕ)) : D + box J ≠ slab a b hab := by
  intro hD
  have hImage := congrArg (Finset.image (twoSplit a b hab)) hD
  rw [Finset.image_add (twoSplit a b hab), image_box_twoSplit, image_slab_twoSplit] at hImage
  let pr : ((ℕ × ℕ) × (Remaining a b → ℕ)) →+ (ℕ × ℕ) := AddMonoidHom.fst _ _
  have hProj := congrArg (Finset.image pr) hImage
  rw [Finset.image_add pr] at hProj
  change ((D.image (twoSplit a b hab)).image Prod.fst) +
    ((twoBox a b J ×ˢ box (remainingAxes a b J)).image Prod.fst) =
    (Gadget.points ×ˢ box (Finset.univ : Finset (Remaining a b))).image Prod.fst at hProj
  rw [Finset.product_image_fst ⟨0, zero_mem_box _⟩,
    Finset.product_image_fst ⟨0, zero_mem_box _⟩, twoBox_both ha hb] at hProj
  exact Gadget.square_impossible _ hProj

end Slabs

end FanTringali
-- from Conjectures.FanTringaliSlices.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: height slices

These are the height-zero and height-one arguments in Section 2 of the
repository proof. The statements quantify over arbitrary finite coordinate
sets and arbitrary finite subsets of the nonnegative integer lattice.
-/

open scoped Pointwise

namespace FanTringali

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The slice at coordinate `h` equal to `n`. -/
def slice (h : ι) (n : ℕ) (X : Finset (ι → ℕ)) : Finset (ι → ℕ) :=
  X.filter fun x => x h = n

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem mem_slice {h : ι} {n : ℕ} {X : Finset (ι → ℕ)} {x : ι → ℕ} :
    x ∈ slice h n X ↔ x ∈ X ∧ x h = n := Finset.mem_filter

omit [Fintype ι] [DecidableEq ι] in
theorem zero_mem_slice {h : ι} {X : Finset (ι → ℕ)} (hX : 0 ∈ X) :
    0 ∈ slice h 0 X := mem_slice.mpr ⟨hX, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem slice_of_all {h : ι} {n : ℕ} {X : Finset (ι → ℕ)}
    (hX : ∀ x ∈ X, x h = n) : slice h n X = X :=
  Finset.filter_eq_self.mpr hX

omit [DecidableEq ι] in
theorem slice_zero_add (h : ι) (A B : Finset (ι → ℕ)) :
    slice h 0 (A + B) = slice h 0 A + slice h 0 B := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz, hz₀⟩ := mem_slice.mp hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    change x h + y h = 0 at hz₀
    refine Finset.mem_add.mpr ⟨x, mem_slice.mpr ⟨hx, by omega⟩,
      y, mem_slice.mpr ⟨hy, by omega⟩, rfl⟩
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨hx, hx₀⟩ := mem_slice.mp hx
    obtain ⟨hy, hy₀⟩ := mem_slice.mp hy
    apply mem_slice.mpr
    refine ⟨Finset.add_mem_add hx hy, ?_⟩
    change x h + y h = 0
    omega

omit [DecidableEq ι] in
theorem slice_add_low (h : ι) (n : ℕ) (A B : Finset (ι → ℕ))
    (hA : ∀ x ∈ A, x h = 0) :
    slice h n (A + B) = A + slice h n B := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz, hzₙ⟩ := mem_slice.mp hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    have hx₀ := hA x hx
    change x h + y h = n at hzₙ
    exact Finset.mem_add.mpr ⟨x, hx, y, mem_slice.mpr ⟨hy, by omega⟩, rfl⟩
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨hy, hyₙ⟩ := mem_slice.mp hy
    refine mem_slice.mpr ⟨Finset.add_mem_add hx hy, ?_⟩
    change x h + y h = n
    rw [hA x hx, zero_add, hyₙ]

/-- The geometric hypotheses used in the height-one graph construction. -/
structure Layered (h : ι) (U : Finset ι) (X : Finset (ι → ℕ)) : Prop where
  zero_mem : 0 ∈ X
  height_le : ∀ x ∈ X, x h ≤ 1
  high : ∃ x ∈ X, x h = 1
  bottom : slice h 0 X = box U

theorem Layered.nonzero {h : ι} {U : Finset ι} {X : Finset (ι → ℕ)}
    (hX : Layered h U X) : X ≠ 0 := by
  intro hzero
  obtain ⟨x, hx, hxh⟩ := hX.high
  have hx₀ : x = 0 := by simpa only [hzero, Finset.mem_zero] using hx
  have : (0 : ℕ) = 1 := by simpa only [hx₀, Pi.zero_apply] using hxh
  omega

theorem Layered.height_notMem {h : ι} {U : Finset ι} {X : Finset (ι → ℕ)}
    (hX : Layered h U X) : h ∉ U := by
  intro hh
  have he := axis_mem_box hh
  rw [← hX.bottom] at he
  have := (mem_slice.mp he).2
  simp at this

theorem layered_factor_low {h : ι} {U : Finset ι} {X A B : Finset (ι → ℕ)}
    (hX : Layered h U X) (hA : 0 ∈ A) (hB : 0 ∈ B) (hAB : A + B = X)
    (hLow : ∀ a ∈ A, a h = 0) :
    ∃ J : Finset ι, J ⊆ U ∧ A = box J ∧ Layered h (U \ J) B := by
  have hBottom : A + slice h 0 B = box U := by
    rw [← slice_add_low h 0 A B hLow, hAB, hX.bottom]
  obtain ⟨J, hJU, hAJ, hBJ⟩ := factors_of_box hA (zero_mem_slice hB) hBottom
  refine ⟨J, hJU, hAJ, hB, ?_, ?_, hBJ⟩
  · intro b hb
    apply hX.height_le b
    rw [← hAB]
    exact right_subset_sum (A := A) (B := B) hA hb
  · obtain ⟨z, hz, hzh⟩ := hX.high
    rw [← hAB] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    have hah := hLow a ha
    change a h + b h = 1 at hzh
    exact ⟨b, hb, by omega⟩

/-- In a reduced binary factorization of a height-one set, precisely one factor
can have positive height; the other is a Boolean box. -/
theorem layered_factor {h : ι} {U : Finset ι} {X A B : Finset (ι → ℕ)}
    (hX : Layered h U X) (hA : 0 ∈ A) (hB : 0 ∈ B) (hAB : A + B = X) :
    (∃ J : Finset ι, J ⊆ U ∧ A = box J ∧ Layered h (U \ J) B) ∨
    (∃ J : Finset ι, J ⊆ U ∧ B = box J ∧ Layered h (U \ J) A) := by
  by_cases hLow : ∀ a ∈ A, a h = 0
  · exact Or.inl (layered_factor_low hX hA hB hAB hLow)
  · right
    simp only [not_forall] at hLow
    obtain ⟨a, ha, hah⟩ := hLow
    have hLowB : ∀ b ∈ B, b h = 0 := by
      intro b hb
      have hab : a + b ∈ X := by
        rw [← hAB]
        exact Finset.add_mem_add ha hb
      have hbound := hX.height_le _ hab
      change a h + b h ≤ 1 at hbound
      omega
    exact layered_factor_low hX hB hA (by simpa only [add_comm B A] using hAB) hLowB

end FanTringali
-- from Conjectures.FanTringaliStack.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: marked slices

The graph construction uses one height coordinate, one marker coordinate, and
an arbitrary finite collection of ordinary coordinates. Divisibility by a low
box can be tested independently on every marked upper slice.
-/

open scoped Pointwise

namespace FanTringali

abbrev Marked (ι : Type*) := Option (Option ι)

def lift {ι : Type*} (h m : ℕ) (x : ι → ℕ) : Marked ι → ℕ
  | none => h
  | some none => m
  | some (some i) => x i

def readOrdinary {ι : Type*} (x : Marked ι → ℕ) : ι → ℕ := fun i => x (some (some i))

@[simp] theorem lift_height {ι : Type*} (h m : ℕ) (x : ι → ℕ) : lift h m x none = h := rfl
@[simp] theorem lift_marker {ι : Type*} (h m : ℕ) (x : ι → ℕ) :
    lift h m x (some none) = m := rfl
@[simp] theorem lift_ordinary {ι : Type*} (h m : ℕ) (x : ι → ℕ) (i : ι) :
    lift h m x (some (some i)) = x i := rfl
@[simp] theorem read_lift {ι : Type*} (h m : ℕ) (x : ι → ℕ) :
    readOrdinary (lift h m x) = x := rfl

theorem lift_read {ι : Type*} (x : Marked ι → ℕ) :
    lift (x none) (x (some none)) (readOrdinary x) = x := by
  funext i
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

theorem lift_injective {ι : Type*} (h m : ℕ) : Function.Injective (lift (ι := ι) h m) :=
  fun _ _ hxy => congrArg readOrdinary hxy

@[simp] theorem lift_add {ι : Type*} (h m h' m' : ℕ) (x y : ι → ℕ) :
    lift h m x + lift h' m' y = lift (h+h') (m+m') (x+y) := by
  funext i
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

@[simp] theorem lift_zero {ι : Type*} : lift (ι := ι) 0 0 0 = 0 := by
  funext i
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

/-- Adjoin two zero coordinates. -/
def low {ι : Type*} : (ι → ℕ) →+ (Marked ι → ℕ) where
  toFun := lift 0 0
  map_zero' := lift_zero
  map_add' x y := (lift_add 0 0 0 0 x y).symm

section MarkedFinsets

variable {ι : Type*} [Fintype ι]

def row (h m : ℕ) (A : Finset (Marked ι → ℕ)) : Finset (ι → ℕ) :=
  (A.filter fun x => x none = h ∧ x (some none) = m).image readOrdinary

@[simp] theorem mem_row {h m : ℕ} {A : Finset (Marked ι → ℕ)} {x : ι → ℕ} :
    x ∈ row h m A ↔ lift h m x ∈ A := by
  simp only [row, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, hyh, hym⟩, hyx⟩
    have heq : lift h m x = y := by rw [← hyx, ← hyh, ← hym]; exact lift_read y
    exact heq ▸ hy
  · intro hx
    exact ⟨lift h m x, ⟨hx, rfl, rfl⟩, rfl⟩

theorem ext_rows {A B : Finset (Marked ι → ℕ)}
    (hrows : ∀ h m, row h m A = row h m B) : A = B := by
  ext x
  have hh := congrArg (fun C => readOrdinary x ∈ C) (hrows (x none) (x (some none)))
  exact eq_iff_iff.mp (by simpa only [mem_row, lift_read] using hh)

theorem row_add_low (h m : ℕ) (A : Finset (Marked ι → ℕ)) (T : Finset (ι → ℕ)) :
    row h m (A + T.image low) = row h m A + T := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, t, ht, heq⟩ := Finset.mem_add.mp (mem_row.mp hx)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    have hah : a none = h := by simpa [low] using congrFun heq none
    have ham : a (some none) = m := by simpa [low] using congrFun heq (some none)
    refine Finset.mem_add.mpr ⟨readOrdinary a, mem_row.mpr ?_, y, hy, ?_⟩
    · rw [← hah, ← ham, lift_read]
      exact ha
    · exact congrArg readOrdinary heq
  · intro hx
    obtain ⟨a, ha, t, ht, rfl⟩ := Finset.mem_add.mp hx
    apply mem_row.mpr
    refine Finset.mem_add.mpr ⟨lift h m a, mem_row.mp ha, low t,
      Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
    simp only [low, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lift_add, add_zero]

/-- A bottom row and finitely many separately marked upper rows. -/
def stack (B : Finset (ι → ℕ)) (S : Finset ℕ) (F : ℕ → Finset (ι → ℕ)) :
    Finset (Marked ι → ℕ) :=
  B.image low ∪ S.biUnion (fun m => (F m).image (lift 1 m))

@[simp] theorem mem_stack {B : Finset (ι → ℕ)} {S : Finset ℕ}
    {F : ℕ → Finset (ι → ℕ)} {x : Marked ι → ℕ} :
    x ∈ stack B S F ↔
      (x none = 0 ∧ x (some none) = 0 ∧ readOrdinary x ∈ B) ∨
      (x none = 1 ∧ x (some none) ∈ S ∧ readOrdinary x ∈ F (x (some none))) := by
  simp only [stack, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨m, hm, y, hy, rfl⟩)
    · exact Or.inl ⟨rfl, rfl, hy⟩
    · exact Or.inr ⟨rfl, hm, hy⟩
  · rintro (⟨hh, hm, hx⟩ | ⟨hh, hm, hx⟩)
    · left
      refine ⟨readOrdinary x, hx, ?_⟩
      change lift 0 0 (readOrdinary x) = x
      simpa only [hh, hm] using lift_read x
    · right
      refine ⟨x (some none), hm, readOrdinary x, hx, ?_⟩
      rw [← hh, lift_read]

theorem row_stack_bottom (B : Finset (ι → ℕ)) (S : Finset ℕ)
    (F : ℕ → Finset (ι → ℕ)) : row 0 0 (stack B S F) = B := by
  ext x
  simp

theorem row_stack_upper (B : Finset (ι → ℕ)) (S : Finset ℕ)
    (F : ℕ → Finset (ι → ℕ)) {m : ℕ} (hm : m ∈ S) :
    row 1 m (stack B S F) = F m := by
  ext x
  simp [hm]

theorem row_stack_other (B : Finset (ι → ℕ)) (S : Finset ℕ)
    (F : ℕ → Finset (ι → ℕ)) {h m : ℕ} (hBottom : ¬(h=0 ∧ m=0))
    (hUpper : ¬(h=1 ∧ m∈S)) : row h m (stack B S F) = ∅ := by
  ext x
  simp only [mem_row, mem_stack, lift_height, lift_marker, read_lift, Finset.notMem_empty,
    iff_false]
  rintro (⟨hh, hm, _⟩ | ⟨hh, hm, _⟩)
  · exact hBottom ⟨hh, hm⟩
  · exact hUpper ⟨hh, hm⟩

/-- Unique quotients on individual rows assemble into a unique quotient of the
whole marked construction. -/
theorem uniqueQuotient_stack {B T QB : Finset (ι → ℕ)} {S : Finset ℕ}
    {F Q : ℕ → Finset (ι → ℕ)} (hB : UniqueQuotient B T QB)
    (hF : ∀ m ∈ S, UniqueQuotient (F m) T (Q m)) (hT : 0 ∈ T) :
    UniqueQuotient (stack B S F) (T.image low) (stack QB S Q) := by
  have hRows : ∀ h m, row h m (stack QB S Q) + T = row h m (stack B S F) := by
    intro h m
    by_cases hBottom : h=0 ∧ m=0
    · obtain ⟨rfl, rfl⟩ := hBottom
      rw [row_stack_bottom, row_stack_bottom]
      exact hB.sum_eq
    · by_cases hUpper : h=1 ∧ m∈S
      · obtain ⟨rfl, hm⟩ := hUpper
        rw [row_stack_upper _ _ _ hm, row_stack_upper _ _ _ hm]
        exact (hF m hm).sum_eq
      · rw [row_stack_other _ _ _ hBottom hUpper,
          row_stack_other _ _ _ hBottom hUpper, Finset.empty_add]
  constructor
  · apply ext_rows
    intro h m
    rw [row_add_low]
    exact hRows h m
  · intro D hD
    apply ext_rows
    intro h m
    have hh : row h m D + T = row h m (stack B S F) := by
      rw [← row_add_low, hD]
    by_cases hBottom : h=0 ∧ m=0
    · obtain ⟨rfl, rfl⟩ := hBottom
      rw [row_stack_bottom] at hh ⊢
      exact hB.unique _ hh
    · by_cases hUpper : h=1 ∧ m∈S
      · obtain ⟨rfl, hm⟩ := hUpper
        rw [row_stack_upper _ _ _ hm] at hh ⊢
        exact (hF m hm).unique _ hh
      · rw [row_stack_other _ _ _ hBottom hUpper] at hh ⊢
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' := left_subset_sum (A := row h m D) (B := T) hT hx
        rw [hh] at hx'
        exact Finset.notMem_empty x hx'

variable [DecidableEq ι]

def markedAxes (J : Finset ι) : Finset (Marked ι) := J.image (fun i => some (some i))

omit [Fintype ι] in
@[simp] theorem mem_markedAxes {J : Finset ι} {i : ι} :
    some (some i) ∈ markedAxes J ↔ i ∈ J := by simp [markedAxes]

omit [Fintype ι] in
@[simp] theorem height_not_mem_markedAxes (J : Finset ι) : none ∉ markedAxes J := by
  simp [markedAxes]

omit [Fintype ι] in
@[simp] theorem marker_not_mem_markedAxes (J : Finset ι) : some none ∉ markedAxes J := by
  simp [markedAxes]

theorem image_box_low (J : Finset ι) : (box J).image low = box (markedAxes J) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hy₁, hy₀⟩ := mem_box.mp hy
    apply mem_box.mpr
    constructor
    · intro i
      cases i with
      | none => exact Nat.zero_le _
      | some i => cases i with
        | none => exact Nat.zero_le _
        | some i => exact hy₁ i
    · intro i hi
      cases i with
      | none => rfl
      | some i => cases i with
        | none => rfl
        | some i => exact hy₀ i (by simpa using hi)
  · intro hx
    obtain ⟨hx₁, hx₀⟩ := mem_box.mp hx
    refine Finset.mem_image.mpr ⟨readOrdinary x, ?_, ?_⟩
    · apply mem_box.mpr
      exact ⟨fun i => hx₁ (some (some i)),
        fun i hi => hx₀ (some (some i)) (by simpa using hi)⟩
    · change lift 0 0 (readOrdinary x) = x
      simpa only [hx₀ none (height_not_mem_markedAxes J),
        hx₀ (some none) (marker_not_mem_markedAxes J)] using lift_read x

theorem layered_stack {U : Finset ι} {S : Finset ℕ} {F : ℕ → Finset (ι → ℕ)}
    (hHigh : ∃ m ∈ S, (F m).Nonempty) :
    Layered none (markedAxes U) (stack (box U) S F) := by
  constructor
  · apply mem_stack.mpr
    exact Or.inl ⟨rfl, rfl, zero_mem_box U⟩
  · intro x hx
    rcases mem_stack.mp hx with ⟨hh, _, _⟩ | ⟨hh, _, _⟩ <;> omega
  · obtain ⟨m, hm, x, hx⟩ := hHigh
    refine ⟨lift 1 m x, mem_stack.mpr (Or.inr ⟨rfl, hm, hx⟩), rfl⟩
  · rw [← image_box_low]
    ext x
    simp only [mem_slice, mem_stack]
    constructor
    · rintro ⟨(⟨hh, hm, hx⟩ | ⟨hh, _, _⟩), hx₀⟩
      · refine Finset.mem_image.mpr ⟨readOrdinary x, hx, ?_⟩
        change lift 0 0 (readOrdinary x) = x
        simpa only [hh, hm] using lift_read x
      · omega
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨Or.inl ⟨rfl, rfl, hy⟩, rfl⟩

end MarkedFinsets

end FanTringali
-- from Conjectures.FanTringaliGraph.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: the graph construction

A graph is recorded by its finitely many forbidden pairs. The allowed subsets
are exactly its cliques. A separate marked slab realizes each forbidden pair.
An additional unrestricted Boolean upper slice ensures positive height also
when the forbidden-pair list is empty; it imposes no additional restriction.
-/

open scoped Pointwise

namespace FanTringali

/-- A finite list of unordered nonedge constraints, with either orientation.
Repeated constraints are harmless. -/
structure Constraints (ι : Type*) where
  size : ℕ
  left : Fin size → ι
  right : Fin size → ι
  distinct : ∀ e, left e ≠ right e

section Graph

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cliques in the graph whose nonedges are the recorded constraints. -/
def Compatible (C : Constraints ι) (J : Finset ι) : Prop :=
  ∀ e, ¬(C.left e ∈ J ∧ C.right e ∈ J)

omit [Fintype ι] [DecidableEq ι] in
theorem compatible_mono {C : Constraints ι} {J K : Finset ι}
    (hK : Compatible C K) (hJK : J ⊆ K) : Compatible C J :=
  fun e h => hK e ⟨hJK h.1, hJK h.2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem compatible_empty (C : Constraints ι) : Compatible C ∅ := by
  intro e h
  exact Finset.notMem_empty _ h.1

omit [Fintype ι] [DecidableEq ι] in
theorem compatible_singleton (C : Constraints ι) (i : ι) : Compatible C {i} := by
  intro e h
  have hl := Finset.mem_singleton.mp h.1
  have hr := Finset.mem_singleton.mp h.2
  exact C.distinct e (hl.trans hr.symm)

def constraintRows (C : Constraints ι) (m : ℕ) : Finset (ι → ℕ) :=
  if hm : 0 < m ∧ m ≤ C.size then
    slab (C.left ⟨m-1, by omega⟩) (C.right ⟨m-1, by omega⟩)
      (C.distinct ⟨m-1, by omega⟩)
  else box Finset.univ

@[simp] theorem constraintRows_zero (C : Constraints ι) :
    constraintRows C 0 = box Finset.univ := by simp [constraintRows]

theorem constraintRows_succ (C : Constraints ι) (e : Fin C.size) :
    constraintRows C (e.val+1) = slab (C.left e) (C.right e) (C.distinct e) := by
  unfold constraintRows
  split_ifs with hm
  · have he : (⟨e.val+1-1, by omega⟩ : Fin C.size) = e := by
      apply Fin.ext
      simp only [Nat.add_sub_cancel]
    simp only [he]
  · have he := e.isLt
    omega

/-- The finite lattice set encoding the graph. -/
def graphSet (C : Constraints ι) : Finset (Marked ι → ℕ) :=
  stack (box Finset.univ) (Finset.range (C.size+1)) (constraintRows C)

theorem graphSet_layered (C : Constraints ι) :
    Layered none (markedAxes Finset.univ) (graphSet C) := by
  apply layered_stack
  refine ⟨0, by simp, ?_⟩
  rw [constraintRows_zero]
  exact ⟨0, zero_mem_box _⟩

theorem graphSet_row (C : Constraints ι) (e : Fin C.size) :
    row 1 (e.val+1) (graphSet C) = slab (C.left e) (C.right e) (C.distinct e) := by
  rw [graphSet, row_stack_upper]
  · exact constraintRows_succ C e
  · simp only [Finset.mem_range]
    have he := e.isLt
    omega

/-- A box divides the construction precisely when its axes form a clique; in
that case the quotient is unique among all finite subsets. -/
theorem graph_uniqueQuotient {C : Constraints ι} {J : Finset ι}
    (hJ : Compatible C J) :
    ∃ Q, UniqueQuotient (graphSet C) (box (markedAxes J)) Q := by
  classical
  have hRows : ∀ m ∈ Finset.range (C.size+1),
      ∃ Q, UniqueQuotient (constraintRows C m) (box J) Q := by
    intro m hm
    by_cases hm₀ : m=0
    · subst m
      rw [constraintRows_zero]
      exact ⟨_, uniqueQuotient_box (Finset.subset_univ _)⟩
    · have hmBound := Finset.mem_range.mp hm
      let e : Fin C.size := ⟨m-1, by omega⟩
      have he : m = e.val+1 := by dsimp [e]; omega
      rw [he, constraintRows_succ]
      exact slab_uniqueQuotient (C.distinct e) J (hJ e)
  let Q : ℕ → Finset (ι → ℕ) := fun m =>
    if hm : m ∈ Finset.range (C.size+1) then Classical.choose (hRows m hm) else ∅
  have hQ : ∀ m ∈ Finset.range (C.size+1),
      UniqueQuotient (constraintRows C m) (box J) (Q m) := by
    intro m hm
    dsimp only [Q]
    simp only [hm, dite_true]
    exact Classical.choose_spec (hRows m hm)
  have h := uniqueQuotient_stack
    (uniqueQuotient_box (U := Finset.univ) (J := J) (Finset.subset_univ _)) hQ
    (zero_mem_box J)
  rw [image_box_low] at h
  exact ⟨_, h⟩

theorem graph_compatible_of_quotient {C : Constraints ι} {J : Finset ι}
    {D : Finset (Marked ι → ℕ)} (hD : D + box (markedAxes J) = graphSet C) :
    Compatible C J := by
  intro e he
  have hh := congrArg (row 1 (e.val+1)) hD
  rw [← image_box_low, row_add_low, graphSet_row] at hh
  exact slab_no_quotient_both (C.distinct e) J he.1 he.2 _ hh

theorem graph_box_divisor_iff (C : Constraints ι) (J : Finset ι) :
    (∃ D, D + box (markedAxes J) = graphSet C) ↔ Compatible C J := by
  constructor
  · rintro ⟨D, hD⟩
    exact graph_compatible_of_quotient hD
  · intro hJ
    obtain ⟨Q, hQ⟩ := graph_uniqueQuotient hJ
    exact ⟨Q, hQ.sum_eq⟩

omit [Fintype ι] in
/-- Every subset of the ordinary marked axes comes from a unique set of
ordinary coordinates. -/
theorem subset_markedAxes {U : Finset ι} {K : Finset (Marked ι)}
    (hK : K ⊆ markedAxes U) : ∃ J, J ⊆ U ∧ markedAxes J = K := by
  let J := U.filter fun i => some (some i) ∈ K
  refine ⟨J, Finset.filter_subset _ _, ?_⟩
  ext i
  cases i with
  | none =>
    have hi : (none : Marked ι) ∉ K := fun hi => height_not_mem_markedAxes U (hK hi)
    simp [hi]
  | some i => cases i with
    | none =>
      have hi : (some none : Marked ι) ∉ K :=
        fun hi => marker_not_mem_markedAxes U (hK hi)
      simp [hi]
    | some i =>
      simp only [mem_markedAxes, J, Finset.mem_filter]
      constructor
      · exact And.right
      · intro hi
        exact ⟨mem_markedAxes.mp (hK hi), hi⟩

omit [Fintype ι] in
theorem markedAxes_injective : Function.Injective (markedAxes (ι := ι)) := by
  intro J K h
  ext i
  have hh := congrArg (fun S => some (some i) ∈ S) h
  simpa only [mem_markedAxes] using eq_iff_iff.mp hh

omit [Fintype ι] in
theorem markedAxes_subset_iff {J K : Finset ι} : markedAxes J ⊆ markedAxes K ↔ J ⊆ K := by
  constructor
  · intro h i hi
    exact mem_markedAxes.mp (h (mem_markedAxes.mpr hi))
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact mem_markedAxes.mpr (h hi)

omit [Fintype ι] in
theorem markedAxes_card (J : Finset ι) : (markedAxes J).card = J.card := by
  apply Finset.card_image_of_injective
  intro i j h
  exact Option.some.inj (Option.some.inj h)

end Graph

end FanTringali
-- from Conjectures.FanTringaliFactorizations.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: factorization classification

For a height-one set with a Boolean bottom slice and unique box quotients,
its atomic factorization lengths are one plus the cardinalities of its maximal
box divisors. The graph module identifies those divisors with cliques.
-/

open scoped Pointwise

namespace FanTringali

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Maximality is among the box divisors supported on the bottom axes. -/
def MaximalBoxDivisor (U : Finset ι) (X : Finset (ι → ℕ)) (J : Finset ι) : Prop :=
  J ⊆ U ∧ (∃ Q, Q + box J = X) ∧
    ∀ K, J ⊆ K → K ⊆ U → (∃ Q, Q + box K = X) → K = J

/-- Removing a low box preserves the height-one structure and removes exactly
its axes from the bottom slice. -/
theorem layered_box_quotient {h : ι} {U J : Finset ι} {X Q : Finset (ι → ℕ)}
    (hX : Layered h U X) (hJ : J ⊆ U) (hQ : Q + box J = X) :
    Layered h (U \ J) Q := by
  have hQ₀ : 0 ∈ Q := by
    apply (zero_mem_of_zero_mem_add (A := Q) (B := box J) ?_).1
    rw [hQ]
    exact hX.zero_mem
  have hLow : ∀ x ∈ box J, x h = 0 := by
    intro x hx
    exact (mem_box.mp hx).2 h (fun hh => hX.height_notMem (hJ hh))
  obtain ⟨K, _, hK, hLayer⟩ := layered_factor_low hX (zero_mem_box J) hQ₀
    (by simpa only [add_comm (box J) Q] using hQ) hLow
  have hKJ : K = J := box_injective hK.symm
  simpa only [hKJ] using hLayer

theorem atomic_quotient_maximal {h : ι} {U J : Finset ι} {X Q : Finset (ι → ℕ)}
    (hX : Layered h U X) (hJ : J ⊆ U) (hQ : UniqueQuotient X (box J) Q)
    (hAtom : Atom Q) : MaximalBoxDivisor U X J := by
  refine ⟨hJ, ⟨Q, hQ.sum_eq⟩, ?_⟩
  intro K hJK hKU hDiv
  obtain ⟨R, hR⟩ := hDiv
  have hRLayer := layered_box_quotient hX hKU hR
  have hSum : R + box (K \ J) = Q := by
    apply hQ.unique
    rw [add_assoc, box_add (J := K \ J) (K := J) disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset hJK, hR]
  have hZero := hAtom.2.2 R (box (K \ J)) hRLayer.zero_mem (zero_mem_box _) hSum
  rcases hZero with hZero | hZero
  · exact False.elim (hRLayer.nonzero hZero)
  · apply Finset.Subset.antisymm
    · exact Finset.sdiff_eq_empty_iff_subset.mp (box_eq_zero.mp hZero)
    · exact hJK

theorem maximal_quotient_atomic {h : ι} {U J : Finset ι} {X Q : Finset (ι → ℕ)}
    (hX : Layered h U X) (hMax : MaximalBoxDivisor U X J)
    (hQ : Q + box J = X) : Atom Q := by
  have hQlayer := layered_box_quotient hX hMax.1 hQ
  refine ⟨hQlayer.zero_mem, hQlayer.nonzero, ?_⟩
  have hLowZero : ∀ {A B : Finset (ι → ℕ)}, 0 ∈ A → 0 ∈ B → A+B=Q →
      (∃ K, K ⊆ U \ J ∧ A=box K ∧ Layered h ((U \ J) \ K) B) → A=0 := by
    intro A B _ _ hAB hLow
    obtain ⟨K, hK, rfl, _⟩ := hLow
    have hJK : Disjoint J K := by
      apply Finset.disjoint_left.mpr
      intro i hiJ hiK
      exact (Finset.mem_sdiff.mp (hK hiK)).2 hiJ
    have hKU : K ⊆ U := fun _ hi => (Finset.mem_sdiff.mp (hK hi)).1
    have hDiv : B + box (J ∪ K) = X := by
      rw [← box_add hJK]
      calc
        B + (box J + box K) = (box K + B) + box J := by ac_rfl
        _ = X := by rw [hAB, hQ]
    have hUnion : J ∪ K = J := hMax.2.2 (J ∪ K) (Finset.subset_union_left)
      (Finset.union_subset hMax.1 hKU) ⟨B, hDiv⟩
    have hKempty : K = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hiK
      have hiJ : i ∈ J := by rw [← hUnion]; exact Finset.mem_union_right J hiK
      exact Finset.disjoint_left.mp hJK hiJ hiK
    rw [hKempty, box_empty]
  intro A B hA hB hAB
  rcases layered_factor hQlayer hA hB hAB with hLow | hLow
  · exact Or.inl (hLowZero hA hB hAB hLow)
  · exact Or.inr (hLowZero hB hA (by simpa only [add_comm B A] using hAB) hLow)

/-- Every Boolean box has an atomic factorization using its individual axes. -/
theorem box_has_factorization (J : Finset ι) :
    ∃ L : List (Finset (ι → ℕ)),
      (∀ A ∈ L, Atom A) ∧ L.sum = box J ∧ L.length = J.card := by
  induction J using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨L, hAtom, hSum, hLen⟩ := ih
    refine ⟨box {i} :: L, ?_, ?_, ?_⟩
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · exact atom_box_singleton i
      · exact hAtom A hA
    · rw [List.sum_cons, hSum, box_add]
      · simp
      · simpa using hi
    · simp only [List.length_cons, hLen, Finset.card_insert_of_notMem hi]

/-- An arbitrary atomic factorization has exactly one factor with positive
height. The remaining factors together form a box. -/
theorem layered_atomic_factorization {h : ι} {U : Finset ι} {X : Finset (ι → ℕ)}
    (hX : Layered h U X) (L : List (Finset (ι → ℕ)))
    (hAtom : ∀ A ∈ L, Atom A) (hSum : L.sum = X) :
    ∃ J Q, J ⊆ U ∧ Atom Q ∧ Q + box J = X ∧ L.length = J.card+1 := by
  induction L generalizing U X with
  | nil =>
    have hZero : X=0 := by simpa only [List.sum_nil] using hSum.symm
    exact False.elim (hX.nonzero hZero)
  | cons A L ih =>
    have hA : Atom A := hAtom A (List.mem_cons_self)
    have hL : ∀ B ∈ L, Atom B := fun B hB => hAtom B (List.mem_cons_of_mem _ hB)
    have hL₀ : 0 ∈ L.sum := zero_mem_list_sum (fun B hB => (hL B hB).1)
    have hAL : A + L.sum = X := by simpa only [List.sum_cons] using hSum
    rcases layered_factor hX hA.1 hL₀ hAL with hLow | hHigh
    · obtain ⟨K, hKU, hAK, hLayerL⟩ := hLow
      have hKAtom : Atom (box K) := hAK ▸ hA
      obtain ⟨i, rfl⟩ := atom_box_iff_singleton.mp hKAtom
      obtain ⟨J, Q, hJU, hQAtom, hQSum, hLen⟩ := ih hLayerL hL rfl
      have hiJ : i ∉ J := by
        intro hi
        have hh := (Finset.mem_sdiff.mp (hJU hi)).2
        exact hh (by simp)
      have hDisjoint : Disjoint ({i} : Finset ι) J := by simpa using hiJ
      refine ⟨insert i J, Q, ?_, hQAtom, ?_, ?_⟩
      · apply Finset.insert_subset_iff.mpr
        exact ⟨hKU (by simp), fun _ hx => (Finset.mem_sdiff.mp (hJU hx)).1⟩
      · have hBox : box (insert i J) = box {i} + box J := by
          rw [box_add hDisjoint]
          simp
        rw [hBox]
        calc
          Q + (box {i} + box J) = box {i} + (Q + box J) := by ac_rfl
          _ = X := by rw [hQSum, ← hAK, hAL]
      · simp only [List.length_cons, hLen, Finset.card_insert_of_notMem hiJ]
    · obtain ⟨J, hJU, hLJ, _⟩ := hHigh
      refine ⟨J, A, hJU, hA, ?_, ?_⟩
      · rw [← hLJ]
        exact hAL
      · rw [List.length_cons, atomic_factorization_box_length hL hLJ]

/-- Exact abstract classification, including both realization and exclusion of
all other factorization lengths. -/
theorem layered_lengths {h : ι} {U : Finset ι} {X : Finset (ι → ℕ)}
    (hX : Layered h U X)
    (hUnique : ∀ J, J ⊆ U → ∀ Q, Q + box J = X → UniqueQuotient X (box J) Q) :
    Lengths X = {n | ∃ J, MaximalBoxDivisor U X J ∧ n = J.card+1} := by
  ext n
  constructor
  · rintro ⟨L, hAtom, hSum, hLen⟩
    obtain ⟨J, Q, hJU, hQAtom, hQSum, hLJ⟩ := layered_atomic_factorization hX L hAtom hSum
    exact ⟨J, atomic_quotient_maximal hX hJU (hUnique J hJU Q hQSum) hQAtom,
      hLen.symm.trans hLJ⟩
  · rintro ⟨J, hMax, hn⟩
    obtain ⟨Q, hQ⟩ := hMax.2.1
    have hQAtom := maximal_quotient_atomic hX hMax hQ
    obtain ⟨L, hAtom, hSum, hLen⟩ := box_has_factorization J
    refine ⟨Q :: L, ?_, ?_, ?_⟩
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · exact hQAtom
      · exact hAtom A hA
    · rw [List.sum_cons, hSum, hQ]
    · rw [List.length_cons, hLen, hn]

end FanTringali
-- from Conjectures.FanTringaliGraphLengths.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: maximal cliques

The graph set has precisely the factorization lengths `|J| + 1`, where `J`
ranges over maximal cliques. This is the full graph-to-length-set theorem in
arbitrary finite dimension; the radix and general-monoid transfers are separate.
-/

open scoped Pointwise

namespace FanTringali

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inclusion-maximal cliques of a finite graph. -/
def MaximalCompatible (C : Constraints ι) (J : Finset ι) : Prop :=
  Compatible C J ∧ ∀ K, J ⊆ K → Compatible C K → K = J

theorem graph_maximal_iff (C : Constraints ι) (J : Finset ι) :
    MaximalBoxDivisor (markedAxes Finset.univ) (graphSet C) (markedAxes J) ↔
      MaximalCompatible C J := by
  constructor
  · intro hMax
    refine ⟨(graph_box_divisor_iff C J).mp hMax.2.1, ?_⟩
    intro K hJK hK
    apply markedAxes_injective
    apply hMax.2.2 (markedAxes K) (markedAxes_subset_iff.mpr hJK)
      (markedAxes_subset_iff.mpr (Finset.subset_univ _))
    exact (graph_box_divisor_iff C K).mpr hK
  · intro hMax
    refine ⟨markedAxes_subset_iff.mpr (Finset.subset_univ _),
      (graph_box_divisor_iff C J).mpr hMax.1, ?_⟩
    intro K hJK hKU hDiv
    obtain ⟨L, _, hLK⟩ := subset_markedAxes hKU
    have hJL : J ⊆ L := markedAxes_subset_iff.mp (by rw [hLK]; exact hJK)
    have hL : Compatible C L := (graph_box_divisor_iff C L).mp (by rw [hLK]; exact hDiv)
    rw [← hLK, hMax.2 L hJL hL]

/-- Exact factorization-length theorem for every finite graph, including graphs
with no nonedges and graphs of arbitrary finite dimension. -/
theorem graph_lengths (C : Constraints ι) :
    Lengths (graphSet C) = {n | ∃ J, MaximalCompatible C J ∧ n=J.card+1} := by
  have hUnique : ∀ K, K ⊆ markedAxes (Finset.univ : Finset ι) →
      ∀ Q, Q + box K = graphSet C → UniqueQuotient (graphSet C) (box K) Q := by
    intro K hKU Q hQ
    obtain ⟨J, _, hJK⟩ := subset_markedAxes hKU
    subst K
    obtain ⟨R, hR⟩ := graph_uniqueQuotient (graph_compatible_of_quotient hQ)
    have hQR := hR.unique Q hQ
    rw [hQR]
    exact hR
  rw [layered_lengths (graphSet_layered C) hUnique]
  ext n
  constructor
  · rintro ⟨K, hMax, hn⟩
    obtain ⟨J, _, hJK⟩ := subset_markedAxes hMax.1
    subst K
    exact ⟨J, (graph_maximal_iff C J).mp hMax, by simpa only [markedAxes_card] using hn⟩
  · rintro ⟨J, hMax, hn⟩
    exact ⟨markedAxes J, (graph_maximal_iff C J).mpr hMax,
      by simpa only [markedAxes_card] using hn⟩

end FanTringali
-- from Conjectures.FanTringaliBlocks.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: prescribed spectra

A disjoint union of complete graphs with orders `w i` has maximal cliques of
exactly those orders. The graph construction therefore realizes every finite
nonempty set of lengths at least two in a finite-dimensional lattice.
-/

open scoped Pointwise

namespace FanTringali

abbrev BlockVertex {I : Type*} (w : I → ℕ) := (i : I) × Fin (w i)
abbrev CrossPair {I : Type*} (w : I → ℕ) :=
  {p : BlockVertex w × BlockVertex w // p.1.1 ≠ p.2.1}

section Blocks

variable {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℕ)

/-- All pairs from different components are forbidden; pairs within a component
are allowed. -/
noncomputable def blockConstraints : Constraints (BlockVertex w) where
  size := Fintype.card (CrossPair w)
  left e := ((Fintype.equivFin (CrossPair w)).symm e).val.1
  right e := ((Fintype.equivFin (CrossPair w)).symm e).val.2
  distinct e := by
    intro he
    have ht := congrArg Sigma.fst he
    exact ((Fintype.equivFin (CrossPair w)).symm e).property ht

/-- One complete component of the graph. -/
def block (i : I) : Finset (BlockVertex w) :=
  (Finset.univ : Finset (Fin (w i))).image (Sigma.mk i)

omit [Fintype I] in
@[simp] theorem mem_block {i : I} {v : BlockVertex w} : v ∈ block w i ↔ v.1=i := by
  rcases v with ⟨j, v⟩
  constructor
  · intro h
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
    exact (congrArg Sigma.fst hu).symm
  · intro h
    dsimp at h
    subst j
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

omit [Fintype I] in
@[simp] theorem card_block (i : I) : (block w i).card = w i := by
  rw [block, Finset.card_image_of_injective _ sigma_mk_injective]
  simp

theorem block_compatible_iff (J : Finset (BlockVertex w)) :
    Compatible (blockConstraints w) J ↔ ∀ x ∈ J, ∀ y ∈ J, x.1=y.1 := by
  constructor
  · intro h x hx y hy
    by_contra hxy
    let p : CrossPair w := ⟨(x,y), hxy⟩
    apply h ((Fintype.equivFin (CrossPair w)) p)
    constructor
    · simpa only [blockConstraints, Equiv.symm_apply_apply, p] using hx
    · simpa only [blockConstraints, Equiv.symm_apply_apply, p] using hy
  · intro h e he
    exact ((Fintype.equivFin (CrossPair w)).symm e).property
      (h _ he.1 _ he.2)

theorem block_compatible (i : I) : Compatible (blockConstraints w) (block w i) := by
  apply (block_compatible_iff w _).mpr
  intro x hx y hy
  exact ((mem_block w).mp hx).trans ((mem_block w).mp hy).symm

/-- Positivity ensures that every component itself is a nonempty maximal
clique. There are no other maximal cliques. -/
theorem block_maximal_iff [Nonempty I] (hw : ∀ i, 0 < w i)
    (J : Finset (BlockVertex w)) :
    MaximalCompatible (blockConstraints w) J ↔ ∃ i, J=block w i := by
  constructor
  · intro hMax
    rcases Finset.eq_empty_or_nonempty J with hJ | ⟨v, hv⟩
    · obtain ⟨i⟩ := ‹Nonempty I›
      let v : BlockVertex w := ⟨i, ⟨0, hw i⟩⟩
      have heq := hMax.2 {v} (by simp [hJ]) (compatible_singleton _ v)
      have hv : v ∈ J := by rw [← heq]; simp
      rw [hJ] at hv
      exact False.elim (Finset.notMem_empty v hv)
    · refine ⟨v.1, (hMax.2 (block w v.1) ?_ (block_compatible w v.1)).symm⟩
      intro x hx
      apply (mem_block w).mpr
      exact (block_compatible_iff w J).mp hMax.1 x hx v hv
  · rintro ⟨i, rfl⟩
    refine ⟨block_compatible w i, ?_⟩
    intro K hK hCompat
    apply Finset.Subset.antisymm
    · intro x hx
      let v : BlockVertex w := ⟨i, ⟨0, hw i⟩⟩
      have hv : v ∈ K := hK ((mem_block w).mpr rfl)
      exact (mem_block w).mpr ((block_compatible_iff w K).mp hCompat x hx v hv)
    · exact hK

theorem block_graph_lengths [Nonempty I] (hw : ∀ i, 0 < w i) :
    Lengths (graphSet (blockConstraints w)) = {n | ∃ i, n=w i+1} := by
  rw [graph_lengths]
  ext n
  constructor
  · rintro ⟨J, hMax, hn⟩
    obtain ⟨i, rfl⟩ := (block_maximal_iff w hw J).mp hMax
    exact ⟨i, by simpa only [card_block] using hn⟩
  · rintro ⟨i, hn⟩
    exact ⟨block w i, (block_maximal_iff w hw _).mpr ⟨i, rfl⟩,
      by simpa only [card_block] using hn⟩

end Blocks

/-- The finite-dimensional set realizing a requested finite spectrum. -/
noncomputable def spectrumSet (S : Finset ℕ) :
    Finset (Marked (BlockVertex (fun i : S => i.val-1)) → ℕ) :=
  graphSet (blockConstraints (fun i : S => i.val-1))

theorem spectrumSet_zero (S : Finset ℕ) : 0 ∈ spectrumSet S :=
  (graphSet_layered _).zero_mem

/-- Every finite nonempty subset of `{2,3,...}` is realized in some finite
nonnegative integer lattice. This theorem includes the entire requested set of
lengths, with no additional lengths. -/
theorem finite_spectrum_lattice (S : Finset ℕ) (hS : S.Nonempty)
    (hmin : ∀ n ∈ S, 2 ≤ n) : Lengths (spectrumSet S) = (S : Set ℕ) := by
  obtain ⟨s, hs⟩ := hS
  let : Nonempty S := ⟨⟨s, hs⟩⟩
  have hw : ∀ i : S, 0 < i.val-1 := by
    intro i
    have hi := hmin i.val i.property
    omega
  rw [spectrumSet, block_graph_lengths _ hw]
  ext n
  constructor
  · rintro ⟨i, hn⟩
    have hi := hmin i.val i.property
    have heq : n=i.val := by omega
    exact heq ▸ i.property
  · intro hn
    refine ⟨⟨n, hn⟩, ?_⟩
    have hnmin := hmin n hn
    dsimp
    omega

end FanTringali
-- from Conjectures.FanTringaliRadix.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: radix transfer

A sufficiently large radix embeds a finite nonnegative integer lattice set
into the nonnegative integers. Every reduced divisor lies inside the original
set; the no-carry bound therefore recovers all divisors, atoms, and atomic
factorizations, including those not selected in advance.
-/

open scoped Pointwise

namespace FanTringali

/-- Little-endian radix evaluation of a vector of fixed finite length. -/
def radix (b : ℕ) : {d : ℕ} → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | d+1, x => x 0 + b * radix b (fun i : Fin d => x i.succ)

@[simp] theorem radix_zero (b d : ℕ) : radix b (0 : Fin d → ℕ) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change 0 + b * radix b (0 : Fin d → ℕ) = 0
    rw [ih]
    simp

theorem radix_add (b d : ℕ) (x y : Fin d → ℕ) :
    radix b (x+y) = radix b x + radix b y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change x 0 + y 0 + b * radix b (fun i => x i.succ + y i.succ) =
      (x 0 + b * radix b (fun i => x i.succ)) +
        (y 0 + b * radix b (fun i => y i.succ))
    have hTail := ih (fun i => x i.succ) (fun i => y i.succ)
    change radix b (fun i => x i.succ + y i.succ) =
      radix b (fun i => x i.succ) + radix b (fun i => y i.succ) at hTail
    rw [hTail, Nat.mul_add]
    ac_rfl

def radixHom (b d : ℕ) : (Fin d → ℕ) →+ ℕ where
  toFun := radix b
  map_zero' := radix_zero b d
  map_add' := radix_add b d

theorem radix_injective_bounded (b d : ℕ) (hb : 0 < b) (x y : Fin d → ℕ)
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b) (hxy : radix b x = radix b y) : x=y := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    have hHead : x 0 = y 0 := by
      have hm := congrArg (fun n => n % b) hxy
      simpa only [radix, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0),
        Nat.mod_eq_of_lt (hy 0)] using hm
    have hMul : b * radix b (fun i : Fin d => x i.succ) =
        b * radix b (fun i : Fin d => y i.succ) := by
      simpa only [radix, hHead, Nat.add_left_cancel_iff] using hxy
    have hTail := ih (fun i => x i.succ) (fun i => y i.succ)
      (fun i => hx i.succ) (fun i => hy i.succ) (Nat.mul_left_cancel hb hMul)
    funext i
    exact Fin.cases hHead (fun j => congrFun hTail j) i

theorem radix_eq_zero_iff (b d : ℕ) (hb : 0 < b) (x : Fin d → ℕ) :
    radix b x = 0 ↔ x=0 := by
  constructor
  · intro hx
    induction d with
    | zero => funext i; exact Fin.elim0 i
    | succ d ih =>
      have hHead : x 0 = 0 := (Nat.add_eq_zero_iff.mp hx).1
      have hMul : b * radix b (fun i : Fin d => x i.succ) = 0 := (Nat.add_eq_zero_iff.mp hx).2
      have hTail : (fun i : Fin d => x i.succ) = 0 :=
        ih _ ((Nat.mul_eq_zero.mp hMul).resolve_left (Nat.ne_of_gt hb))
      funext i
      exact Fin.cases hHead (fun j => congrFun hTail j) i
  · rintro rfl
    exact radix_zero b d

section Enumeration

variable {ι : Type*} [Fintype ι]

/-- Relabel the coordinates by a finite ordinal. -/
noncomputable def enumerateCoordinates : (ι → ℕ) ≃+ (Fin (Fintype.card ι) → ℕ) where
  toFun x j := x ((Fintype.equivFin ι).symm j)
  invFun y i := y ((Fintype.equivFin ι) i)
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp
  map_add' _ _ := rfl

/-- Additive radix encoding for an arbitrary finite coordinate type. -/
noncomputable def encodeHom (b : ℕ) : (ι → ℕ) →+ ℕ :=
  (radixHom b (Fintype.card ι)).comp enumerateCoordinates.toAddMonoidHom

theorem encode_injective_bounded (b : ℕ) (hb : 0 < b) (x y : ι → ℕ)
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b) (hxy : encodeHom b x = encodeHom b y) : x=y := by
  apply enumerateCoordinates.injective
  apply radix_injective_bounded b _ hb _ _
    (fun j => hx ((Fintype.equivFin ι).symm j))
    (fun j => hy ((Fintype.equivFin ι).symm j)) hxy

theorem encode_eq_zero_iff (b : ℕ) (hb : 0 < b) (x : ι → ℕ) :
    encodeHom b x = 0 ↔ x=0 := by
  change radix b (enumerateCoordinates x) = 0 ↔ x=0
  rw [radix_eq_zero_iff b _ hb]
  exact enumerateCoordinates.map_eq_zero_iff

end Enumeration

end FanTringali
-- from Conjectures.FanTringaliRadixTransfer.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: all divisors under radix

The lift below applies to arbitrary reduced factors of the encoded set. It
therefore establishes preservation of the entire atomic length set, rather
than only preserving the displayed graph factorizations.
-/

open scoped Pointwise

namespace FanTringali

section RadixTransfer

variable {ι : Type*} [Fintype ι]

/-- One uniform coordinate bound for a finite lattice set. -/
def CoordinateBound (M : ℕ) (X : Finset (ι → ℕ)) : Prop := ∀ x ∈ X, ∀ i, x i ≤ M

theorem encode_image_eq_zero (b : ℕ) (hb : 0 < b) (A : Finset (ι → ℕ)) :
    A.image (encodeHom b) = 0 ↔ A=0 := by
  constructor
  · intro hA
    have hEncodedZero : 0 ∈ A.image (encodeHom b) := by rw [hA]; simp
    obtain ⟨z, hz, hz₀⟩ := Finset.mem_image.mp hEncodedZero
    have hzEq : z=0 := (encode_eq_zero_iff b hb z).mp hz₀
    have hZero : 0 ∈ A := hzEq ▸ hz
    ext x
    constructor
    · intro hx
      apply Finset.mem_zero.mpr
      apply (encode_eq_zero_iff b hb x).mp
      have hx' : encodeHom b x ∈ A.image (encodeHom b) := Finset.mem_image.mpr ⟨x,hx,rfl⟩
      rw [hA] at hx'
      exact Finset.mem_zero.mp hx'
    · intro hx
      have hx₀ := Finset.mem_zero.mp hx
      simpa only [hx₀] using hZero
  · rintro rfl
    simp [Finset.singleton_zero]

/-- Every reduced binary factorization of an encoded bounded set lifts to a
binary factorization of the original lattice set. Both lifted factors are
subsets of the original set. -/
theorem radix_divisors_lift (b M : ℕ) (hb : 2*M < b) (X : Finset (ι → ℕ))
    (hX : CoordinateBound M X) (hX₀ : 0 ∈ X) (A B : Finset ℕ)
    (hA : 0 ∈ A) (hB : 0 ∈ B) (hAB : A+B=X.image (encodeHom b)) :
    ∃ A' B' : Finset (ι → ℕ),
      0 ∈ A' ∧ 0 ∈ B' ∧ A' ⊆ X ∧ B' ⊆ X ∧
      A'.image (encodeHom b) = A ∧ B'.image (encodeHom b) = B ∧ A'+B'=X := by
  let A' := X.filter fun x => encodeHom b x ∈ A
  let B' := X.filter fun x => encodeHom b x ∈ B
  have hA'X : A' ⊆ X := Finset.filter_subset _ _
  have hB'X : B' ⊆ X := Finset.filter_subset _ _
  have hImage : ∀ D : Finset ℕ, D ⊆ X.image (encodeHom b) →
      (X.filter fun x => encodeHom b x ∈ D).image (encodeHom b) = D := by
    intro D hD
    ext n
    constructor
    · intro hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      exact (Finset.mem_filter.mp hx).2
    · intro hn
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hD hn)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa only [he] using hn⟩, he⟩
  have hImageA : A'.image (encodeHom b) = A := hImage A (by
    rw [← hAB]
    exact left_subset_sum hB)
  have hImageB : B'.image (encodeHom b) = B := hImage B (by
    rw [← hAB]
    exact right_subset_sum hA)
  have hA'₀ : 0 ∈ A' := Finset.mem_filter.mpr ⟨hX₀, by simpa using hA⟩
  have hB'₀ : 0 ∈ B' := Finset.mem_filter.mpr ⟨hX₀, by simpa using hB⟩
  have hInjSum : ∀ x ∈ A', ∀ y ∈ B', ∀ z ∈ X,
      encodeHom b (x+y) = encodeHom b z → x+y=z := by
    intro x hx y hy z hz he
    apply encode_injective_bounded b (by omega) (x+y) z _ _ he
    · intro i
      have hxi := hX x (hA'X hx) i
      have hyi := hX y (hB'X hy) i
      change x i + y i < b
      omega
    · intro i
      have hzi := hX z hz i
      omega
  refine ⟨A', B', hA'₀, hB'₀, hA'X, hB'X, hImageA, hImageB, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    have hEncoded : encodeHom b (x+y) ∈ X.image (encodeHom b) := by
      rw [map_add, ← hAB]
      exact Finset.add_mem_add (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hEncoded
    have hEq := hInjSum x hx y hy w hw he.symm
    exact hEq ▸ hw
  · intro hz
    have hEncoded : encodeHom b z ∈ A+B := by
      rw [hAB]
      exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
    obtain ⟨a, ha, c, hc, he⟩ := Finset.mem_add.mp hEncoded
    rw [← hImageA] at ha
    rw [← hImageB] at hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_add.mpr ⟨x,hx,y,hy,hInjSum x hx y hy z hz (by simpa only [map_add] using he)⟩

theorem radix_atom_iff (b M : ℕ) (hb : 2*M < b) (X : Finset (ι → ℕ))
    (hX : CoordinateBound M X) : Atom (X.image (encodeHom b)) ↔ Atom X := by
  have hb₀ : 0 < b := by omega
  constructor
  · intro hAtom
    have hX₀ : 0 ∈ X := by
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hAtom.1
      have hx₀ := (encode_eq_zero_iff b hb₀ x).mp he
      exact hx₀ ▸ hx
    refine ⟨hX₀, ?_, ?_⟩
    · intro hZero
      exact hAtom.2.1 ((encode_image_eq_zero b hb₀ X).mpr hZero)
    · intro A B hA hB hAB
      have hImage : A.image (encodeHom b) + B.image (encodeHom b) = X.image (encodeHom b) := by
        rw [← Finset.image_add (encodeHom b), hAB]
      have hImageA₀ : 0 ∈ A.image (encodeHom b) := by
        exact Finset.mem_image.mpr ⟨0,hA,(encodeHom b).map_zero⟩
      have hImageB₀ : 0 ∈ B.image (encodeHom b) := by
        exact Finset.mem_image.mpr ⟨0,hB,(encodeHom b).map_zero⟩
      rcases hAtom.2.2 _ _ hImageA₀ hImageB₀ hImage with hZero | hZero
      · exact Or.inl ((encode_image_eq_zero b hb₀ A).mp hZero)
      · exact Or.inr ((encode_image_eq_zero b hb₀ B).mp hZero)
  · intro hAtom
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨0,hAtom.1,(encodeHom b).map_zero⟩
    · intro hZero
      exact hAtom.2.1 ((encode_image_eq_zero b hb₀ X).mp hZero)
    · intro A B hA hB hAB
      obtain ⟨A',B',hA'₀,hB'₀,_,_,hImageA,hImageB,hSum⟩ :=
        radix_divisors_lift b M hb X hX hAtom.1 A B hA hB hAB
      rcases hAtom.2.2 A' B' hA'₀ hB'₀ hSum with hZero | hZero
      · left
        rw [← hImageA, hZero]
        simp [Finset.singleton_zero]
      · right
        rw [← hImageB, hZero]
        simp [Finset.singleton_zero]

end RadixTransfer

section Lists

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [AddMonoid α] [AddMonoid β]

omit [DecidableEq β] [AddMonoid β] in
theorem factor_subset_list_sum {L : List (Finset α)}
    (hZero : ∀ A ∈ L, 0 ∈ A) {A : Finset α} (hA : A ∈ L) : A ⊆ L.sum := by
  induction L with
  | nil => simp at hA
  | cons B L ih =>
    have hB₀ := hZero B (List.mem_cons_self)
    have hL₀ : ∀ C ∈ L, 0 ∈ C := fun C hC => hZero C (List.mem_cons_of_mem _ hC)
    rcases List.mem_cons.mp hA with rfl | hA
    · exact left_subset_sum (zero_mem_list_sum hL₀)
    · exact (ih hL₀ hA).trans (right_subset_sum hB₀)

theorem image_list_sum (f : α →+ β) (L : List (Finset α)) :
    (L.map (fun A => A.image f)).sum = L.sum.image f := by
  induction L with
  | nil => simp [Finset.singleton_zero]
  | cons A L ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.image_add f]

end Lists

section LengthTransfer

variable {ι : Type*} [Fintype ι]

theorem radix_lift_factorization (b M : ℕ) (hb : 2*M < b) (L : List (Finset ℕ))
    (X : Finset (ι → ℕ)) (hX : CoordinateBound M X) (hX₀ : 0 ∈ X)
    (hAtom : ∀ A ∈ L, Atom A) (hSum : L.sum = X.image (encodeHom b)) :
    ∃ K : List (Finset (ι → ℕ)),
      (∀ A ∈ K, Atom A) ∧ K.sum=X ∧ K.length=L.length := by
  induction L generalizing X with
  | nil =>
    have hImage : X.image (encodeHom b) = 0 := by simpa only [List.sum_nil] using hSum.symm
    have hZero := (encode_image_eq_zero b (by omega) X).mp hImage
    exact ⟨[], by simp, by simpa only [List.sum_nil] using hZero.symm, rfl⟩
  | cons A L ih =>
    have hA := hAtom A List.mem_cons_self
    have hL : ∀ B ∈ L, Atom B := fun B hB => hAtom B (List.mem_cons_of_mem _ hB)
    have hL₀ : 0 ∈ L.sum := zero_mem_list_sum (fun B hB => (hL B hB).1)
    have hAL : A+L.sum = X.image (encodeHom b) := by simpa only [List.sum_cons] using hSum
    obtain ⟨A',B',hA'₀,hB'₀,hA'X,hB'X,hImageA,hImageB,hSum'⟩ :=
      radix_divisors_lift b M hb X hX hX₀ A L.sum hA.1 hL₀ hAL
    have hBoundA : CoordinateBound M A' := fun x hx i => hX x (hA'X hx) i
    have hBoundB : CoordinateBound M B' := fun x hx i => hX x (hB'X hx) i
    have hA' : Atom A' := (radix_atom_iff b M hb A' hBoundA).mp (by rw [hImageA]; exact hA)
    obtain ⟨K,hKAtom,hKSum,hKLen⟩ := ih B' hBoundB hB'₀ hL hImageB.symm
    refine ⟨A'::K, ?_, ?_, ?_⟩
    · intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact hA'
      · exact hKAtom D hD
    · rw [List.sum_cons, hKSum, hSum']
    · simp only [List.length_cons, hKLen]

/-- Radix encoding preserves the complete set of atomic factorization lengths. -/
theorem radix_lengths (b M : ℕ) (hb : 2*M < b) (X : Finset (ι → ℕ))
    (hX : CoordinateBound M X) (hX₀ : 0 ∈ X) :
    Lengths (X.image (encodeHom b)) = Lengths X := by
  ext n
  constructor
  · rintro ⟨L,hAtom,hSum,hLen⟩
    obtain ⟨K,hKAtom,hKSum,hKLen⟩ := radix_lift_factorization b M hb L X hX hX₀ hAtom hSum
    exact ⟨K,hKAtom,hKSum,hKLen.trans hLen⟩
  · rintro ⟨L,hAtom,hSum,hLen⟩
    refine ⟨L.map (fun A => A.image (encodeHom b)), ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
      apply (radix_atom_iff b M hb A ?_).mpr (hAtom A hA)
      intro x hx i
      apply hX x _ i
      rw [← hSum]
      exact factor_subset_list_sum (fun D hD => (hAtom D hD).1) hA hx
    · rw [image_list_sum, hSum]
    · simpa only [List.length_map] using hLen

/-- An arbitrary finite lattice set containing zero has an integer realization
with exactly the same atomic length set. -/
theorem exists_nat_same_lengths (X : Finset (ι → ℕ)) (hX₀ : 0 ∈ X) :
    ∃ Y : Finset ℕ, 0 ∈ Y ∧ Lengths Y = Lengths X := by
  let M : ℕ := X.sup (fun x => (Finset.univ : Finset ι).sup x)
  have hBound : CoordinateBound M X := by
    intro x hx i
    exact Finset.le_sup_of_le hx (Finset.le_sup (Finset.mem_univ i))
  refine ⟨X.image (encodeHom (2*M+1)), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨0,hX₀,(encodeHom (2*M+1)).map_zero⟩
  · exact radix_lengths (2*M+1) M (by omega) X hBound hX₀

end LengthTransfer

end FanTringali
-- from Conjectures.FanTringaliNatural.lean

/-!
# Fan–Tringali's power-monoid length-set conjecture: nonnegative integers

For every finite nonempty set of lengths at least two, the disjoint-clique
construction followed by radix encoding produces a finite subset of `ℕ`
containing zero whose full atomic factorization-length set is exactly the
prescribed set.

This is the reduced `ℕ₀` realization statement from Fan and Tringali (2018), §5.
The construction follows `results/fan-tringali-power-monoid-lengths/PROOF.md`,
Sections 1–4. Transfer to arbitrary non-torsion monoids is formalized separately.
-/

namespace FanTringali

/-- Full realization of every finite nonempty subset of `{2,3,...}` in the
reduced finitary power monoid of the nonnegative integers. -/
theorem finite_spectrum_nat (S : Finset ℕ) (hS : S.Nonempty)
    (hmin : ∀ n ∈ S, 2 ≤ n) :
    ∃ X : Finset ℕ, 0 ∈ X ∧ Lengths X = (S : Set ℕ) := by
  obtain ⟨X,hX₀,hLengths⟩ := exists_nat_same_lengths (spectrumSet S) (spectrumSet_zero S)
  exact ⟨X,hX₀,hLengths.trans (finite_spectrum_lattice S hS hmin)⟩

end FanTringali
-- from Conjectures.FanTringaliMonoidBasic.lean

/-!
# Fan–Tringali's length-set conjecture

The ordinary and restricted finitary power monoids of an arbitrary monoid.
The definitions follow Fan and Tringali, *Power monoids: A bridge between
factorization theory and arithmetic combinatorics* (2018), §§2.1.1 and 3.
In particular, “infinite order” means infinitely many distinct positive
powers, not merely the absence of a positive power equal to the identity.
The latter is weaker in a monoid without cancellation.

The length predicates also retain the authors' exact convention: only the
identity has an empty-word factorization; nonidentity units have no lengths
(Lemma 2.2(iii) and Remark 2.3). They do not silently substitute the different
convention that assigns length zero to every unit.

This file proves the finite-set unit and divisor facts used in Proposition
3.2(iii). The normalization and transfer in Theorem 3.8 are proved in the
subsequent modules; no published transfer theorem is assumed.
-/

open scoped Pointwise

namespace FanTringali

section Monoid

variable {H : Type*} [Monoid H] [DecidableEq H]

/-- The source's positive-power definition of infinite order. -/
def HasInfinitePowers (u : H) : Prop :=
  Set.Infinite (Set.range fun n : ℕ => u ^ (n + 1))

/-- An atom of the ordinary finitary power monoid. -/
def PowerAtom (A : Finset H) : Prop := A.Nonempty ∧ Irreducible A

/-- The restricted power monoid consists of finite sets meeting the unit group. -/
def MeetsUnits (A : Finset H) : Prop := ∃ a ∈ A, IsUnit a

/-- The source's atom predicate when factors must meet the unit group. -/
def RestrictedAtom (A : Finset H) : Prop :=
  MeetsUnits A ∧ ¬IsUnit A ∧
    ∀ B C : Finset H, MeetsUnits B → MeetsUnits C →
      A = B * C → IsUnit B ∨ IsUnit C

/-- Literal word lengths of atomic factorizations in the ordinary power monoid. -/
def PowerLengths (A : Finset H) : Set ℕ :=
  {n | ∃ L : List (Finset H), (∀ B ∈ L, PowerAtom B) ∧ L.prod = A ∧ L.length = n}

/-- Literal word lengths of atomic factorizations in the restricted power monoid. -/
def RestrictedLengths (A : Finset H) : Set ℕ :=
  {n | ∃ L : List (Finset H), (∀ B ∈ L, RestrictedAtom B) ∧ L.prod = A ∧ L.length = n}

theorem powerAtom_iff {A : Finset H} : PowerAtom A ↔
    A.Nonempty ∧ ¬IsUnit A ∧
      ∀ B C : Finset H, B.Nonempty → C.Nonempty →
        A = B * C → IsUnit B ∨ IsUnit C := by
  constructor
  · rintro ⟨hA, h⟩
    exact ⟨hA, h.not_isUnit, fun _ _ _ _ he => h.isUnit_or_isUnit he⟩
  · rintro ⟨hA, hu, hf⟩
    refine ⟨hA, hu, ?_⟩
    intro B C he
    have hBC : (B * C).Nonempty := he ▸ hA
    exact hf B C (Finset.mul_nonempty.mp hBC).1 (Finset.mul_nonempty.mp hBC).2 he

theorem one_mem_mul {A B : Finset H} (hA : 1 ∈ A) (hB : 1 ∈ B) :
    1 ∈ A * B := by
  simpa using Finset.mul_mem_mul hA hB

theorem one_mem_list_prod {L : List (Finset H)} (hL : ∀ A ∈ L, 1 ∈ A) :
    1 ∈ L.prod := by
  induction L with
  | nil => simp
  | cons A L ih =>
    exact one_mem_mul (hL A (by simp)) (ih fun B hB => hL B (by simp [hB]))

theorem subset_mul_left_of_one {A B : Finset H} (hB : 1 ∈ B) : A ⊆ A * B := by
  intro x hx
  exact Finset.mem_mul.mpr ⟨x, hx, 1, hB, mul_one x⟩

theorem subset_mul_right_of_one {A B : Finset H} (hA : 1 ∈ A) : B ⊆ A * B := by
  intro x hx
  exact Finset.mem_mul.mpr ⟨1, hA, x, hx, one_mul x⟩

/-- Among sets containing the identity, only the identity singleton is a unit. -/
theorem finset_unit_eq_one {A : Finset H} (hA : 1 ∈ A) (hu : IsUnit A) : A = 1 := by
  obtain ⟨B, hAB, _⟩ := isUnit_iff_exists.mp hu
  have hmem : (1 : H) ∈ A * B := by rw [hAB]; simp
  obtain ⟨a, ha, b, hb, _⟩ := Finset.mem_mul.mp hmem
  have hb1 : b = 1 := by
    apply Finset.mem_one.mp
    rw [← hAB]
    simpa using Finset.mul_mem_mul hA hb
  apply Finset.Subset.antisymm
  · intro x hx
    apply Finset.mem_one.mpr
    have hxb : x * b ∈ A * B := Finset.mul_mem_mul hx hb
    rw [hAB, hb1, mul_one] at hxb
    exact Finset.mem_one.mp hxb
  · exact Finset.one_subset.mpr hA

/-- Infinitely many positive powers force injectivity even without cancellation. -/
theorem pow_injective_of_infinitePowers {u : H} (hu : HasInfinitePowers u) :
    Function.Injective (fun n : ℕ => u ^ n) := by
  have impossible (a b : ℕ) (hab : a < b) (he : u ^ a = u ^ b) : False := by
    have reduce : ∀ n : ℕ, ∃ k < b, u ^ n = u ^ k := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n < b
        · exact ⟨n, hn, rfl⟩
        · have hm : a + (n - b) < n := by omega
          obtain ⟨k, hk, hpow⟩ := ih (a + (n - b)) hm
          refine ⟨k, hk, ?_⟩
          calc
            u ^ n = u ^ (b + (n - b)) := by congr 1; omega
            _ = u ^ b * u ^ (n - b) := pow_add _ _ _
            _ = u ^ a * u ^ (n - b) := by rw [← he]
            _ = u ^ (a + (n - b)) := (pow_add _ _ _).symm
            _ = u ^ k := hpow
    apply hu
    apply ((Finset.range b).image fun k => u ^ k).finite_toSet.subset
    rintro x ⟨n, rfl⟩
    obtain ⟨k, hk, heq⟩ := reduce (n + 1)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, heq.symm⟩
  intro a b he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact impossible a b h he
  · exact impossible b a h he.symm

section DedekindFinite

variable [IsDedekindFiniteMonoid H]

/-- The units are precisely the singleton sets whose point is a unit. -/
theorem finset_isUnit_iff {A : Finset H} :
    IsUnit A ↔ ∃ a : H, A = {a} ∧ IsUnit a := by
  constructor
  · intro hA
    obtain ⟨B, hAB, _⟩ := isUnit_iff_exists.mp hA
    have hmem : (1 : H) ∈ A * B := by rw [hAB]; simp
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_mul.mp hmem
    have hbu : IsUnit b := IsUnit.of_mul_eq_one_right a hab
    refine ⟨a, ?_, IsUnit.of_mul_eq_one b hab⟩
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨ha, fun x hx => ?_⟩
    apply hbu.mul_right_cancel
    have hxb : x * b ∈ A * B := Finset.mul_mem_mul hx hb
    have hx1 : x * b = 1 := Finset.mem_one.mp (hAB ▸ hxb)
    exact hx1.trans hab.symm
  · rintro ⟨a, rfl, ha⟩
    exact ha.finset

theorem meetsUnits_mul_iff {A B : Finset H} :
    MeetsUnits (A * B) ↔ MeetsUnits A ∧ MeetsUnits B := by
  constructor
  · rintro ⟨x, hx, hu⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    exact ⟨⟨a, ha, isUnit_of_mul_isUnit_left hu⟩,
      ⟨b, hb, isUnit_of_mul_isUnit_right hu⟩⟩
  · rintro ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
    exact ⟨a * b, Finset.mul_mem_mul ha hb, hua.mul hub⟩

theorem restrictedAtom_iff {A : Finset H} (hA : MeetsUnits A) :
    RestrictedAtom A ↔ PowerAtom A := by
  constructor
  · rintro ⟨_, hu, hf⟩
    refine ⟨⟨hA.choose, hA.choose_spec.1⟩, hu, ?_⟩
    intro B C he
    have hBC := meetsUnits_mul_iff.mp (he ▸ hA)
    exact hf B C hBC.1 hBC.2 he
  · rintro ⟨_, h⟩
    exact ⟨hA, h.not_isUnit, fun _ _ _ _ he => h.isUnit_or_isUnit he⟩

theorem meetsUnits_of_mem_list {L : List (Finset H)} (hL : MeetsUnits L.prod) :
    ∀ A ∈ L, MeetsUnits A := by
  induction L with
  | nil => simp
  | cons B L ih =>
    have hBL : MeetsUnits B ∧ MeetsUnits L.prod := meetsUnits_mul_iff.mp hL
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · exact hBL.1
    · exact ih hBL.2 A hA

/-- Proposition 3.2(iii), at the level of the actual length set of each element. -/
theorem restrictedLengths_eq_powerLengths {A : Finset H} (hA : MeetsUnits A) :
    RestrictedLengths A = PowerLengths A := by
  ext n
  constructor
  · rintro ⟨L, hL, hprod, hlen⟩
    refine ⟨L, ?_, hprod, hlen⟩
    intro B hB
    exact (restrictedAtom_iff (hL B hB).1).mp (hL B hB)
  · rintro ⟨L, hL, hprod, hlen⟩
    have hunit : MeetsUnits L.prod := hprod.symm ▸ hA
    refine ⟨L, ?_, hprod, hlen⟩
    intro B hB
    exact (restrictedAtom_iff (meetsUnits_of_mem_list hunit B hB)).mpr (hL B hB)

end DedekindFinite
end Monoid
end FanTringali
-- from Conjectures.FanTringaliMonoidNormalization.lean

/-!
# Fan–Tringali's length-set conjecture

The unit normalization in Fan–Tringali (2018), Theorem 3.8. The monoid need
not be commutative or cancellative. A factorization whose product contains
the identity can be changed, using units on the sides of each factor, into
one of the same length in which every factor contains the identity.
Atom preservation follows from proved unit-multiplication equivalences.
-/

open scoped Pointwise

namespace FanTringali

variable {H : Type*} [Monoid H] [DecidableEq H]

theorem unit_pair_cancel (A B : Finset H) (u : Hˣ) :
    (A * {(↑u⁻¹ : H)}) * ({(↑u : H)} * B) = A * B := by
  calc
    _ = A * (({(↑u⁻¹ : H)} * {(↑u : H)}) * B) := by simp only [mul_assoc]
    _ = A * B := by simp [Finset.singleton_one]

theorem factor_subset_list_prod {L : List (Finset H)}
    (hL : ∀ A ∈ L, 1 ∈ A) {A : Finset H} (hA : A ∈ L) : A ⊆ L.prod := by
  induction L with
  | nil => simp at hA
  | cons B L ih =>
    have hB : 1 ∈ B := hL B (by simp)
    have hTail : ∀ C ∈ L, 1 ∈ C := fun C hC => hL C (by simp [hC])
    rcases List.mem_cons.mp hA with rfl | hA
    · exact subset_mul_left_of_one (one_mem_list_prod hTail)
    · exact (ih hTail hA).trans (subset_mul_right_of_one hB)

section DedekindFinite

variable [IsDedekindFiniteMonoid H]

/-- Two factors whose product contains one admit a unit normalization. -/
theorem normalize_two {A B C : Finset H} (hA : 1 ∈ A) (he : B * C = A) :
    ∃ u : Hˣ, 1 ∈ B * {(↑u⁻¹ : H)} ∧ 1 ∈ {(↑u : H)} * C ∧
      (B * {(↑u⁻¹ : H)}) * ({(↑u : H)} * C) = A := by
  have hmem : (1 : H) ∈ B * C := he.symm ▸ hA
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.mem_mul.mp hmem
  let u := Units.mkOfMulEqOne b c hbc
  refine ⟨u, ?_, ?_, (unit_pair_cancel B C u).trans he⟩
  · apply Finset.mem_mul.mpr
    exact ⟨b, hb, c, by simp [u, Units.mkOfMulEqOne], hbc⟩
  · apply Finset.mem_mul.mpr
    exact ⟨b, by simp [u, Units.mkOfMulEqOne], c, hc, hbc⟩

/-- A leading unit can be distributed through a word without changing its length.
This proves the noncommutative normalization rather than assuming a transfer theorem. -/
theorem normalize_atom_list (L : List (Finset H)) (u : Hˣ)
    (hL : ∀ A ∈ L, PowerAtom A) (hOne : 1 ∈ {(↑u : H)} * L.prod) :
    ∃ K : List (Finset H), (∀ A ∈ K, PowerAtom A) ∧ (∀ A ∈ K, 1 ∈ A) ∧
      K.prod = {(↑u : H)} * L.prod ∧ K.length = L.length := by
  induction L generalizing u with
  | nil =>
    have hu' : (1 : H) = (u : H) := by simpa using hOne
    have hu : (u : H) = 1 := hu'.symm
    refine ⟨[], by simp, by simp, ?_, rfl⟩
    simp [hu, Finset.singleton_one]
  | cons A L ih =>
    have hA := hL A (by simp)
    have hTail : ∀ B ∈ L, PowerAtom B := fun B hB => hL B (by simp [hB])
    have hOne' : (1 : H) ∈ ({(↑u : H)} * A) * L.prod := by
      simpa only [List.prod_cons, mul_assoc] using hOne
    obtain ⟨z, hz, b, hb, hzb⟩ := Finset.mem_mul.mp hOne'
    obtain ⟨p, hp, a, ha, hpaz⟩ := Finset.mem_mul.mp hz
    have hpu : p = (u : H) := Finset.mem_singleton.mp hp
    subst p
    subst z
    let v := Units.mkOfMulEqOne ((u : H) * a) b hzb
    let A' : Finset H := ({(↑u : H)} * A) * {(↑v⁻¹ : H)}
    have hAone : (1 : H) ∈ A' := by
      apply Finset.mem_mul.mpr
      refine ⟨(u : H) * a, Finset.mul_mem_mul (by simp) ha,
        b, by simp [v, Units.mkOfMulEqOne], hzb⟩
    have hAatom : PowerAtom A' := by
      refine ⟨⟨1, hAone⟩, ?_⟩
      exact (irreducible_mul_isUnit v⁻¹.isUnit.finset).mpr
        ((irreducible_isUnit_mul u.isUnit.finset).mpr hA.2)
    have hTailone : (1 : H) ∈ {(↑v : H)} * L.prod := by
      apply Finset.mem_mul.mpr
      exact ⟨(u : H) * a, by simp [v, Units.mkOfMulEqOne], b, hb, hzb⟩
    obtain ⟨K, hK, hKone, hKprod, hKlen⟩ := ih v hTail hTailone
    refine ⟨A' :: K, ?_, ?_, ?_, by simp [hKlen]⟩
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact hAatom
      · exact hK B hB
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact hAone
      · exact hKone B hB
    · rw [List.prod_cons, hKprod]
      exact (unit_pair_cancel ({(↑u : H)} * A) L.prod v).trans
        (by simp only [List.prod_cons, mul_assoc])

theorem normalize_factorization {A : Finset H} (hA : 1 ∈ A)
    {n : ℕ} (hn : n ∈ PowerLengths A) :
    ∃ L : List (Finset H), (∀ B ∈ L, PowerAtom B) ∧ (∀ B ∈ L, 1 ∈ B) ∧
      L.prod = A ∧ L.length = n := by
  obtain ⟨L, hL, hprod, hlen⟩ := hn
  have hOne : (1 : H) ∈ {(↑(1 : Hˣ) : H)} * L.prod := by
    simpa [hprod, Finset.singleton_one] using hA
  obtain ⟨K, hK, hKone, hKprod, hKlen⟩ := normalize_atom_list L 1 hL hOne
  exact ⟨K, hK, hKone, by simpa [hprod, Finset.singleton_one] using hKprod, hKlen.trans hlen⟩

end DedekindFinite
end FanTringali
-- from Conjectures.FanTringaliMonoidTransfer.lean

/-!
# Fan–Tringali's length-set conjecture

The length-set transfer in Fan–Tringali (2018), Theorem 3.8 and Theorem
4.11(i), proved from the injective power map and the unit normalization.
Every factor is lifted back to a finite subset of the natural numbers;
atomicity and both directions of length equality are proved explicitly.
-/

open scoped Pointwise

namespace FanTringali

variable {H : Type*} [Monoid H] [DecidableEq H]

/-- The finite-set image of the natural-number power homomorphism. -/
def powerImage (u : H) (X : Finset ℕ) : Finset H := X.image fun n => u ^ n

theorem powerImage_zero (u : H) : powerImage u 0 = 1 := by
  change ({0} : Finset ℕ).image (fun n => u ^ n) = {1}
  simp

theorem powerImage_one_mem (u : H) {X : Finset ℕ} (hX : 0 ∈ X) :
    1 ∈ powerImage u X := by
  exact Finset.mem_image.mpr ⟨0, hX, pow_zero u⟩

theorem powerImage_add (u : H) (X Y : Finset ℕ) :
    powerImage u (X + Y) = powerImage u X * powerImage u Y := by
  ext z
  constructor
  · intro hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hn
    exact Finset.mem_mul.mpr ⟨u ^ a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      u ^ b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, (pow_add u a b).symm⟩
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨m + n, Finset.add_mem_add hm hn, pow_add u m n⟩

theorem powerImage_injective {u : H} (hu : Function.Injective (fun n : ℕ => u ^ n)) :
    Function.Injective (powerImage u) := Finset.image_injective hu

theorem powerImage_eq_one_iff {u : H} (hu : Function.Injective (fun n : ℕ => u ^ n))
    {X : Finset ℕ} : powerImage u X = 1 ↔ X = 0 := by
  rw [← powerImage_zero u]
  exact (powerImage_injective hu).eq_iff

theorem powerImage_sum (u : H) (L : List (Finset ℕ)) :
    powerImage u L.sum = (L.map (powerImage u)).prod := by
  induction L with
  | nil => simpa using powerImage_zero u
  | cons A L ih => simp only [List.sum_cons, List.map_cons, List.prod_cons, powerImage_add, ih]

/-- Pull back a divisor using the finite ambient natural-number set. -/
def powerPreimage (u : H) (X : Finset ℕ) (A : Finset H) : Finset ℕ :=
  X.filter fun n => u ^ n ∈ A

theorem powerPreimage_zero_mem (u : H) {X : Finset ℕ} {A : Finset H}
    (hX : 0 ∈ X) (hA : 1 ∈ A) : 0 ∈ powerPreimage u X A := by
  simp [powerPreimage, hX, hA]

theorem powerImage_preimage (u : H) {X : Finset ℕ} {A : Finset H}
    (hA : A ⊆ powerImage u X) : powerImage u (powerPreimage u X A) = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hn).2
  · intro hx
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp (hA hx)
    exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, he.symm ▸ hx⟩, he⟩

theorem finset_isUnit_mul_unit_iff (A : Finset H) (u : Hˣ) :
    IsUnit (A * {(↑u : H)}) ↔ IsUnit A :=
  Units.isUnit_mul_units A (Units.map (Finset.singletonMonoidHom : H →* Finset H) u)

theorem finset_isUnit_unit_mul_iff (A : Finset H) (u : Hˣ) :
    IsUnit ({(↑u : H)} * A) ↔ IsUnit A :=
  Units.isUnit_units_mul (Units.map (Finset.singletonMonoidHom : H →* Finset H) u) A

section DedekindFinite

variable [IsDedekindFiniteMonoid H]

/-- The power embedding preserves and reflects the actual ordinary power-monoid atoms. -/
theorem powerAtom_powerImage_iff (u : H)
    (hu : Function.Injective (fun n : ℕ => u ^ n)) {X : Finset ℕ} (hX : 0 ∈ X) :
    PowerAtom (powerImage u X) ↔ Atom X := by
  constructor
  · rintro ⟨_, hAtom⟩
    refine ⟨hX, ?_, ?_⟩
    · intro hzero
      exact hAtom.ne_one (by rw [hzero, powerImage_zero])
    · intro B C hB hC he
      have hproduct : powerImage u X = powerImage u B * powerImage u C := by
        rw [← powerImage_add, he]
      rcases hAtom.isUnit_or_isUnit hproduct with h | h
      · exact Or.inl ((powerImage_eq_one_iff hu).mp
          (finset_unit_eq_one (powerImage_one_mem u hB) h))
      · exact Or.inr ((powerImage_eq_one_iff hu).mp
          (finset_unit_eq_one (powerImage_one_mem u hC) h))
  · intro hAtom
    have hOne := powerImage_one_mem u hX
    refine ⟨⟨1, hOne⟩, ?_, ?_⟩
    · intro hunit
      exact hAtom.2.1 ((powerImage_eq_one_iff hu).mp (finset_unit_eq_one hOne hunit))
    · intro B C he
      obtain ⟨v, hB, hC, hBC⟩ := normalize_two hOne he.symm
      let D := powerPreimage u X (B * {(↑v⁻¹ : H)})
      let E := powerPreimage u X ({(↑v : H)} * C)
      have hD : powerImage u D = B * {(↑v⁻¹ : H)} :=
        powerImage_preimage u (by rw [← hBC]; exact subset_mul_left_of_one hC)
      have hE : powerImage u E = {(↑v : H)} * C :=
        powerImage_preimage u (by rw [← hBC]; exact subset_mul_right_of_one hB)
      have hDzero : 0 ∈ D := powerPreimage_zero_mem u hX hB
      have hEzero : 0 ∈ E := powerPreimage_zero_mem u hX hC
      have hDE : D + E = X := by
        apply powerImage_injective hu
        rw [powerImage_add, hD, hE, hBC]
      rcases hAtom.2.2 D E hDzero hEzero hDE with h | h
      · apply Or.inl
        apply (finset_isUnit_mul_unit_iff B v⁻¹).mp
        rw [← hD, h, powerImage_zero]
        exact isUnit_one
      · apply Or.inr
        apply (finset_isUnit_unit_mul_iff C v).mp
        rw [← hE, h, powerImage_zero]
        exact isUnit_one

/-- Theorem 3.8: equality of the literal length sets, with normalization discharged. -/
theorem powerLengths_powerImage (u : H)
    (hu : Function.Injective (fun n : ℕ => u ^ n)) {X : Finset ℕ} (hX : 0 ∈ X) :
    PowerLengths (powerImage u X) = Lengths X := by
  ext n
  constructor
  · intro hn
    obtain ⟨L, hL, hOne, hprod, hlen⟩ :=
      normalize_factorization (powerImage_one_mem u hX) hn
    let K := L.map (powerPreimage u X)
    have hSub : ∀ A ∈ L, A ⊆ powerImage u X := by
      intro A hA
      rw [← hprod]
      exact factor_subset_list_prod hOne hA
    have hImage : ∀ A ∈ L, powerImage u (powerPreimage u X A) = A :=
      fun A hA => powerImage_preimage u (hSub A hA)
    have hZero : ∀ A ∈ L, 0 ∈ powerPreimage u X A :=
      fun A hA => powerPreimage_zero_mem u hX (hOne A hA)
    refine ⟨K, ?_, ?_, by simpa [K] using hlen⟩
    · intro D hD
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hD
      apply (powerAtom_powerImage_iff u hu (hZero A hA)).mp
      rw [hImage A hA]
      exact hL A hA
    · apply powerImage_injective hu
      rw [powerImage_sum]
      have hm : K.map (powerImage u) = L := by
        dsimp [K]
        rw [List.map_map]
        have hm' : L.map (fun A => powerImage u (powerPreimage u X A)) = L.map id := by
          apply List.map_congr_left
          intro A hA
          exact hImage A hA
        simpa only [Function.comp_def, List.map_id] using hm'
      rw [hm, hprod]
  · rintro ⟨L, hL, hsum, hlen⟩
    refine ⟨L.map (powerImage u), ?_, ?_, by simpa using hlen⟩
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
      exact (powerAtom_powerImage_iff u hu (hL B hB).1).mpr (hL B hB)
    · rw [← powerImage_sum, hsum]

/-- The same element realizes the same set in the restricted power monoid. -/
theorem restrictedLengths_powerImage (u : H)
    (hu : Function.Injective (fun n : ℕ => u ^ n)) {X : Finset ℕ} (hX : 0 ∈ X) :
    RestrictedLengths (powerImage u X) = Lengths X := by
  rw [restrictedLengths_eq_powerLengths
    ⟨1, powerImage_one_mem u hX, isUnit_one⟩, powerLengths_powerImage u hu hX]

end DedekindFinite
end FanTringali
-- from Conjectures.FanTringaliMonoid.lean

/-!
# Fan–Tringali's length-set conjecture

The original conjecture in §5 of Yushuang Fan and Salvatore Tringali,
*Power monoids: A bridge between factorization theory and arithmetic
combinatorics*, J. Algebra 512 (2018), 252–294.

The graph construction and no-carry encoding follow the existing recorded
argument in `results/fan-tringali-power-monoid-lengths/PROOF.md`, committed by
Cinna Davis in `0d5b985640ecc020f8b99b6e3b1ebc2d8a7fbbe4`. The transfer
to arbitrary noncommutative Dedekind-finite monoids is proved in
`FanTringaliMonoidBasic`, `FanTringaliMonoidNormalization`, and
`FanTringaliMonoidTransfer`, following the original authors' Proposition
3.2(iii) and Theorem 3.8. No unformalized transfer theorem is a hypothesis.

“Non-torsion” has exactly the original positive-power-set meaning. The same
actual finite set realizes the prescribed length set in both the ordinary
and restricted finitary power monoids. No assertion about prescribed
factorization multiplicities or the separate survey supplement is made.
-/

open scoped Pointwise

namespace FanTringali

variable {H : Type*} [Monoid H] [DecidableEq H] [IsDedekindFiniteMonoid H]

/-- The original fully quantified realization, for both power monoids of every
Dedekind-finite monoid with an infinite positive-power orbit. -/
theorem finite_spectrum_power_monoids (hH : ∃ u : H, HasInfinitePowers u)
    (S : Finset ℕ) (hS : S.Nonempty) (hmin : ∀ n ∈ S, 2 ≤ n) :
    ∃ X : Finset H, X.Nonempty ∧ MeetsUnits X ∧
      PowerLengths X = (S : Set ℕ) ∧ RestrictedLengths X = (S : Set ℕ) := by
  obtain ⟨u, hu⟩ := hH
  obtain ⟨A, hA, hLengths⟩ := finite_spectrum_nat S hS hmin
  have hOne := powerImage_one_mem u hA
  have hinj := pow_injective_of_infinitePowers hu
  refine ⟨powerImage u A, ⟨1, hOne⟩, ⟨1, hOne, isUnit_one⟩, ?_, ?_⟩
  · exact (powerLengths_powerImage u hinj hA).trans hLengths
  · exact (restrictedLengths_powerImage u hinj hA).trans hLengths

end FanTringali

/-! ## Bridge to the platform definitions (added for this submission) -/

theorem solution {H : Type*} [Monoid H] [DecidableEq H] [IsDedekindFiniteMonoid H]
    (_hH : ∃ u : H, (Set.range fun n : ℕ => u^(n+1)).Infinite)
    (S : Finset ℕ) (_hS : S.Nonempty) (_hmin : ∀ i ∈ S, 2 ≤ i) :
    ∃ A : Finset H, A.Nonempty ∧ Prove2MeFanTringaliPowerLengths.MeetsUnits A ∧
      Prove2MeFanTringaliPowerLengths.lengths A = (S : Set ℕ) ∧
      Prove2MeFanTringaliPowerLengths.restrictedLengths A = (S : Set ℕ) := by
  obtain ⟨X, h1, h2, h3, h4⟩ := FanTringali.finite_spectrum_power_monoids _hH S _hS _hmin
  exact ⟨X, h1, h2, h3, h4⟩
