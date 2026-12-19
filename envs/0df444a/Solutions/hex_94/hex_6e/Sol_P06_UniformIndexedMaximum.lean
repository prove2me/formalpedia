-- Prove2me | solution 1 for P06_UniformIndexedMaximum
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T18:01:51.033288+00:00
-- url     : https://prove2.me/submissions/d72a8066-06e5-45d4-bd09-d669e55ffc01

import Definitions.hex_1b.hex_3a.Def_P06_UniformIndexedMaximumModel
import Theorems.hex_4b.hex_1f.Thm_P06_BalancedIndexedStubPairing
import Theorems.hex_b9.hex_e5.Thm_P06_DominantStubExactCoverResult

set_option autoImplicit false

private theorem indexedOldStubCard (profile : List Nat) :
    Fintype.card (IndexedOldStub profile) = profile.sum := by
  classical
  simp [IndexedOldStub]

private theorem indexedOldStub_get_le_sum (profile : List Nat)
    (i : Fin profile.length) : profile.get i ≤ profile.sum := by
  induction profile with
  | nil => exact Fin.elim0 i
  | cons n tail ih =>
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        change tail.get j ≤ n + tail.sum
        have h := ih j
        omega

private noncomputable def designatedOwnerFiberEquiv
    (profile : List Nat) (a : Fin profile.length) :
    {s : IndexedOldStub profile // s.1 = a} ≃ Fin (profile.get a) where
  toFun s := Fin.cast (congrArg profile.get s.2) s.1.2
  invFun k := ⟨⟨a, k⟩, rfl⟩
  left_inv s := by
    rcases s with ⟨⟨v, k⟩, hv⟩
    simp at hv
    subst v
    rfl
  right_inv _ := rfl

private theorem nonADistinctStubCard (profile : List Nat)
    (a : Fin profile.length) :
    Fintype.card {s : IndexedOldStub profile // s.1 ≠ a} =
      profile.sum - profile.get a := by
  classical
  let p : IndexedOldStub profile → Prop := fun s => s.1 = a
  have hFiber : Fintype.card {s : IndexedOldStub profile // p s} =
      profile.get a := by
    simpa [p] using Fintype.card_congr (designatedOwnerFiberEquiv profile a)
  have hcomp := Fintype.card_subtype_compl
    (α := IndexedOldStub profile) p
  rw [hFiber] at hcomp
  simpa [p, indexedOldStubCard] using hcomp

private theorem noReuse_le_half_total (profile : List Nat) (Q : Nat)
    (pair : Fin Q → IndexedOldStub profile × IndexedOldStub profile)
    (hNoReuse : ∀ i j (b c : Bool),
      indexedPairEndpoint pair i b = indexedPairEndpoint pair j c →
        i = j ∧ b = c) :
    Q ≤ profile.sum / 2 := by
  classical
  let endpoints : Fin Q × Bool → IndexedOldStub profile :=
    fun x => indexedPairEndpoint pair x.1 x.2
  have hinj : Function.Injective endpoints := by
    intro x y hxy
    rcases x with ⟨i, b⟩
    rcases y with ⟨j, c⟩
    dsimp [endpoints] at hxy
    rcases hNoReuse i j b c hxy with ⟨rfl, rfl⟩
    rfl
  have hcard := Fintype.card_le_of_injective endpoints hinj
  have hlarge : 2 * Q ≤ profile.sum := by
    have hcard' : Q * 2 ≤ profile.sum := by
      simpa [endpoints, indexedPairEndpoint, indexedOldStubCard] using hcard
    omega
  omega

private theorem noReuse_le_nonA (profile : List Nat)
    (a : Fin profile.length) (Q : Nat)
    (pair : Fin Q → IndexedOldStub profile × IndexedOldStub profile)
    (hOwners : ∀ i, (pair i).1.1 ≠ (pair i).2.1)
    (hNoReuse : ∀ i j (b c : Bool),
      indexedPairEndpoint pair i b = indexedPairEndpoint pair j c →
        i = j ∧ b = c) :
    Q ≤ profile.sum - profile.get a := by
  classical
  let nonA := {s : IndexedOldStub profile // s.1 ≠ a}
  have hCard : Fintype.card nonA = profile.sum - profile.get a := by
    simpa [nonA] using nonADistinctStubCard profile a
  let side : Fin Q → Bool := fun i =>
    if h : (pair i).1.1 = a then true else false
  let chooseNonA : Fin Q → nonA := fun i =>
    if h : (pair i).1.1 = a then
      ⟨(pair i).2, by
        intro hr
        exact hOwners i (h.trans hr.symm)⟩
    else
      ⟨(pair i).1, h⟩
  have hvalue (i : Fin Q) :
      (chooseNonA i).1 = indexedPairEndpoint pair i (side i) := by
    by_cases h : (pair i).1.1 = a <;>
      simp [chooseNonA, side, indexedPairEndpoint, h]
  have hinj : Function.Injective chooseNonA := by
    intro i j hij
    have hEq : indexedPairEndpoint pair i (side i) =
        indexedPairEndpoint pair j (side j) := by
      rw [← hvalue i, ← hvalue j]
      exact congrArg Subtype.val hij
    exact (hNoReuse i j (side i) (side j) hEq).1
  have hcard := Fintype.card_le_of_injective chooseNonA hinj
  simpa [hCard] using hcard

/-- A maximum-owner profile admits a maximum-cardinality matching on its
original indexed occurrences. The balanced case uses the published antipodal
matching theorem; the dominant case uses the published exact-cover theorem. -/
theorem solution (profile : List Nat) (a : Fin profile.length)
    (hMax : ∀ i, profile.get i ≤ profile.get a) :
    let D := profile.sum
    let d := profile.get a
    let P := min (D / 2) (D - d)
    ∃ pair : Fin P → IndexedOldStub profile × IndexedOldStub profile,
      Function.Injective pair ∧ IndexedOldStubMatching pair ∧
      (∀ Q (other : Fin Q → IndexedOldStub profile × IndexedOldStub profile),
        IndexedOldStubMatching other → Q ≤ P) := by
  classical
  dsimp
  let D := profile.sum
  let d := profile.get a
  let P := min (D / 2) (D - d)
  have hdD : d ≤ D := indexedOldStub_get_le_sum profile a
  have hMaxList : ∀ n, n ∈ profile → n ≤ d := by
    intro n hn
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hn
    rw [← hi]
    exact hMax i
  have hExist :
      ∃ pair : Fin P → IndexedOldStub profile × IndexedOldStub profile,
        Function.Injective pair ∧ IndexedOldStubMatching pair := by
    by_cases hBalanced : d ≤ (D + 1) / 2
    · have hHalf : D / 2 ≤ D - d := by omega
      have hP : P = D / 2 := by
        simp [P, Nat.min_eq_left hHalf]
      have hPair :
          ∃ pair : Fin (D / 2) → IndexedOldStub profile × IndexedOldStub profile,
            Function.Injective pair ∧ IndexedOldStubMatching pair := by
        have hPublished :=
          P06_BalancedIndexedStubPairing profile D d (D / 2) rfl (by omega)
            hMaxList hBalanced
        rcases hPublished with ⟨_, _, _, pair, _, hInjective, hOwnerVals, hNoReuse⟩
        have hOwners : ∀ i, (pair i).1.1 ≠ (pair i).2.1 := by
          intro i hEq
          exact hOwnerVals i (congrArg Fin.val hEq)
        exact ⟨pair, hInjective, ⟨hOwners, hNoReuse⟩⟩
      rw [← hP] at hPair
      exact hPair
    · have hDominant : D - d ≤ d := by omega
      have hNonA : D - d ≤ D / 2 := by omega
      have hP : P = D - d := by
        simp [P, Nat.min_eq_right hNonA]
      have hCapacity : profile.sum - profile.get a ≤ profile.get a := by
        simpa [D, d] using hDominant
      rcases P06_DominantStubExactCoverResult profile a hCapacity with
        ⟨f, hf, _⟩
      let nonA := {s : IndexedOldStub profile // s.1 ≠ a}
      have hCard : Fintype.card nonA = D - d := by
        simpa [nonA, D, d] using nonADistinctStubCard profile a
      let enumerate : nonA ≃ Fin (D - d) :=
        Fintype.equivFinOfCardEq hCard
      let pair : Fin (D - d) → IndexedOldStub profile × IndexedOldStub profile :=
        fun i => (⟨a, f (enumerate.symm i)⟩, (enumerate.symm i).1)
      have hOwners : ∀ i, (pair i).1.1 ≠ (pair i).2.1 := by
        intro i hEq
        exact (enumerate.symm i).2 hEq.symm
      have hNoReuse : ∀ i j (b c : Bool),
          indexedPairEndpoint pair i b = indexedPairEndpoint pair j c →
            i = j ∧ b = c := by
        intro i j b c hEq
        cases b <;> cases c
        · simp [indexedPairEndpoint, pair] at hEq
          have hSub := hf hEq
          exact ⟨(enumerate.symm).injective hSub, rfl⟩
        · simp [indexedPairEndpoint, pair] at hEq
          have hOwner := congrArg (fun s : IndexedOldStub profile => s.1) hEq
          exact False.elim ((enumerate.symm j).2 hOwner.symm)
        · simp [indexedPairEndpoint, pair] at hEq
          have hOwner := congrArg (fun s : IndexedOldStub profile => s.1) hEq
          exact False.elim ((enumerate.symm i).2 hOwner)
        · simp [indexedPairEndpoint, pair] at hEq
          have hValue : (enumerate.symm i).1 = (enumerate.symm j).1 := hEq
          have hSub : enumerate.symm i = enumerate.symm j := Subtype.ext hValue
          exact ⟨(enumerate.symm).injective hSub, rfl⟩
      have hInjective : Function.Injective pair := by
        intro i j hij
        exact (hNoReuse i j false false (congrArg Prod.fst hij)).1
      have hPair :
          ∃ pair : Fin (D - d) → IndexedOldStub profile × IndexedOldStub profile,
            Function.Injective pair ∧ IndexedOldStubMatching pair :=
        ⟨pair, hInjective, hOwners, hNoReuse⟩
      rw [← hP] at hPair
      exact hPair
  rcases hExist with ⟨pair, hInjective, hMatching⟩
  refine ⟨pair, hInjective, hMatching, ?_⟩
  intro Q other hMatchingOther
  have hWhole := noReuse_le_half_total profile Q other hMatchingOther.2
  have hNonA := noReuse_le_nonA profile a Q other hMatchingOther.1 hMatchingOther.2
  exact Nat.le_min.mpr ⟨hWhole, hNonA⟩

#print axioms solution
