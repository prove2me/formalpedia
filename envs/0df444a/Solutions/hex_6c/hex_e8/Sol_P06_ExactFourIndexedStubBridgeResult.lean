-- Prove2me | solution 1 for P06_ExactFourIndexedStubBridgeResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T13:45:20.591587+00:00
-- url     : https://prove2.me/submissions/4b91a5bb-967f-4e84-8d56-b00f4565d723

import Definitions.hex_b5.hex_16.Def_P06_ExactFourIndexedStubBridgeModel
import Mathlib.Tactic.FinCases

private theorem indexedOldStubAt_bijective (profile : List Nat) :
    Function.Bijective (indexedOldStubAt profile) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card (indexedOldStubAt profile)).mpr
  constructor
  · exact indexedOldStubAt_injective profile
  · simp [indexed_old_stub_card_eq_sum]

private theorem indexedOldStubFiber_card (profile : List Nat)
    (v : Fin profile.length) :
    Fintype.card {s : IndexedOldStub profile // s.1 = v} = profile.get v := by
  classical
  calc
    Fintype.card {s : IndexedOldStub profile // s.1 = v} =
        Fintype.card (Fin (profile.get v)) :=
      Fintype.card_congr (indexedOldStubFiberEquiv profile v)
    _ = profile.get v := by simp

private theorem indexedPairFromPositions_noReuse
    {profile : List Nat} {P : Nat}
    (positions : Fin P → Fin profile.sum × Fin profile.sum)
    (hNoReuse : ∀ i j (b c : Bool),
      (if b then (positions i).2 else (positions i).1) =
        (if c then (positions j).2 else (positions j).1) →
      i = j ∧ b = c) :
    ∀ i j (b c : Bool),
      (if b then (indexedPairFromPositions positions i).2
       else (indexedPairFromPositions positions i).1) =
        (if c then (indexedPairFromPositions positions j).2
         else (indexedPairFromPositions positions j).1) →
      i = j ∧ b = c := by
  intro i j b c hEq
  apply hNoReuse i j b c
  cases b <;> cases c <;>
    apply indexedOldStubAt_injective profile <;>
    simpa [indexedPairFromPositions] using hEq

private theorem indexedPairFromPositions_injective
    {profile : List Nat} {P : Nat}
    (positions : Fin P → Fin profile.sum × Fin profile.sum)
    (hNoReuse : ∀ i j (b c : Bool),
      (if b then (positions i).2 else (positions i).1) =
        (if c then (positions j).2 else (positions j).1) →
      i = j ∧ b = c) :
    Function.Injective (indexedPairFromPositions positions) := by
  intro i j hPair
  have hLeft := congrArg Prod.fst hPair
  have hNoReuse' := indexedPairFromPositions_noReuse positions hNoReuse
    i j false false (by simpa using hLeft)
  exact hNoReuse'.1

private theorem indexedPairClause_forget
    {profile : List Nat} {P : Nat}
    (F : Nat) (positions : Fin P → Fin profile.sum × Fin profile.sum)
    (i : Fin P) :
    forgetIndexedClause
      (indexedPairClause F (indexedPairFromPositions positions i) i.val) =
    positionalPairClause profile F
      ((positions i).1.val, (positions i).2.val) i.val := by
  simp [forgetIndexedClause, forgetIndexedStubLiteral, indexedPairClause,
    indexedPairFromPositions, positionalPairClause, indexedOldStubAt_owner]

private theorem indexedPairClause_nodup
    {profile : List Nat} {P : Nat}
    (F : Nat) (positions : Fin P → Fin profile.sum × Fin profile.sum)
    (hDifferent : ∀ i,
      oldStubOwner profile (positions i).1.val ≠
        oldStubOwner profile (positions i).2.val)
    (i : Fin P) :
    (indexedPairClause F (indexedPairFromPositions positions i) i.val).Nodup := by
  have hStubs :
      (indexedPairFromPositions positions i).1 ≠
        (indexedPairFromPositions positions i).2 := by
    intro h
    have hval := congrArg (fun s : IndexedOldStub profile => s.1.val) h
    have hleft := indexedOldStubAt_owner profile (positions i).1
    have hright := indexedOldStubAt_owner profile (positions i).2
    have howner : oldStubOwner profile (positions i).1.val =
        oldStubOwner profile (positions i).2.val := by
      calc
        oldStubOwner profile (positions i).1.val = (indexedOldStubAt profile (positions i).1).1.val :=
          hleft.symm
        _ = (indexedOldStubAt profile (positions i).2).1.val := hval
        _ = oldStubOwner profile (positions i).2.val := hright
    exact hDifferent i howner
  simp [indexedPairClause, hStubs]
theorem indexedPairClause_family_forget
    {profile : List Nat} {P : Nat}
    (F : Nat) (positions : Fin P → Fin profile.sum × Fin profile.sum) :
    List.map forgetIndexedClause (indexedPairClauseFamily F positions) =
      positionalPairClauseFamily F positions := by
  unfold indexedPairClauseFamily positionalPairClauseFamily
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact indexedPairClause_forget F positions i

#print axioms indexedPairClause_family_forget

private theorem balancedPositionPair_noReuse
    {profile : List Nat} {P : Nat}
    (hP : P ≤ profile.sum / 2) :
    ∀ i j (b c : Bool),
      (if b then (balancedPositionPair hP i).2 else (balancedPositionPair hP i).1) =
        (if c then (balancedPositionPair hP j).2 else (balancedPositionPair hP j).1) →
      i = j ∧ b = c := by
  intro i j b c hEq
  have hK : profile.sum / 2 ≤ (profile.sum + 1) / 2 := by omega
  have hi : i.val < profile.sum / 2 := by omega
  have hj : j.val < profile.sum / 2 := by omega
  cases b <;> cases c
  · have hval := congrArg Fin.val hEq
    simp [balancedPositionPair] at hval
    exact ⟨Fin.ext hval, rfl⟩
  · have hval := congrArg Fin.val hEq
    simp [balancedPositionPair] at hval
    have : False := by omega
    exact this.elim
  · have hval := congrArg Fin.val hEq
    simp [balancedPositionPair] at hval
    have : False := by omega
    exact this.elim
  · have hval := congrArg Fin.val hEq
    simp [balancedPositionPair] at hval
    have hij : i.val = j.val := by omega
    exact ⟨Fin.ext hij, rfl⟩

/-- A positional occurrence schedule transfers losslessly to the original
indexed old-stub type. The `Fin P` clause indices and the projected old
variable literals are unchanged, and all endpoint multiplicities remain
injective. -/
theorem solution
    {profile : List Nat} {P : Nat} (F : Nat)
    (positions : Fin P → Fin profile.sum × Fin profile.sum)
    (hDifferent : ∀ i,
      oldStubOwner profile (positions i).1.val ≠
        oldStubOwner profile (positions i).2.val)
    (hNoReuse : ∀ i j (b c : Bool),
      (if b then (positions i).2 else (positions i).1) =
        (if c then (positions j).2 else (positions j).1) →
      i = j ∧ b = c) :
    Fintype.card (IndexedOldStub profile) = profile.sum ∧
    (∀ v : Fin profile.length,
      Fintype.card {s : IndexedOldStub profile // s.1 = v} = profile.get v) ∧
    Function.Bijective (indexedOldStubAt profile) ∧
    Function.Injective (indexedPairFromPositions positions) ∧
    (∀ i,
      (indexedPairFromPositions positions i).1.1.val =
        oldStubOwner profile (positions i).1.val ∧
      (indexedPairFromPositions positions i).2.1.val =
        oldStubOwner profile (positions i).2.val) ∧
    (∀ i,
      (indexedPairFromPositions positions i).1.1.val ≠
        (indexedPairFromPositions positions i).2.1.val) ∧
    (∀ i j (b c : Bool),
      (if b then (indexedPairFromPositions positions i).2
       else (indexedPairFromPositions positions i).1) =
        (if c then (indexedPairFromPositions positions j).2
         else (indexedPairFromPositions positions j).1) →
      i = j ∧ b = c) ∧
    (∀ i,
      forgetIndexedClause
        (indexedPairClause F (indexedPairFromPositions positions i) i.val) =
      positionalPairClause profile F
        ((positions i).1.val, (positions i).2.val) i.val) ∧
    (∀ i,
      (indexedPairClause F (indexedPairFromPositions positions i) i.val).Nodup) ∧
    (indexedPairClauseFamily F positions).length = P := by
  have hMappedDifferent : ∀ i,
      (indexedPairFromPositions positions i).1.1.val ≠
        (indexedPairFromPositions positions i).2.1.val := by
    intro i
    simpa [indexedPairFromPositions, indexedOldStubAt_owner] using hDifferent i
  refine ⟨indexed_old_stub_card_eq_sum profile,
    indexedOldStubFiber_card profile,
    indexedOldStubAt_bijective profile,
    indexedPairFromPositions_injective positions hNoReuse,
    ?_, hMappedDifferent,
    indexedPairFromPositions_noReuse positions hNoReuse,
    ?_, ?_, ?_⟩
  · intro i
    constructor <;> simp [indexedPairFromPositions, indexedOldStubAt_owner]
  · intro i
    exact indexedPairClause_forget F positions i
  · intro i
    exact indexedPairClause_nodup F positions hDifferent i
  · simp [indexedPairClauseFamily]

/-- The published balanced antipodal schedule is a direct instance of the
lossless bridge, once its positional different-owner certificate is supplied. -/
theorem balanced_positional_lift
    (profile : List Nat) (P F : Nat) (hP : P ≤ profile.sum / 2)
    (hDifferent : ∀ i : Fin P,
      oldStubOwner profile (balancedPositionPair hP i).1.val ≠
        oldStubOwner profile (balancedPositionPair hP i).2.val) :
    Fintype.card (IndexedOldStub profile) = profile.sum ∧
    (∀ v : Fin profile.length,
      Fintype.card {s : IndexedOldStub profile // s.1 = v} = profile.get v) ∧
    Function.Bijective (indexedOldStubAt profile) ∧
    Function.Injective (indexedBalancedPair hP) ∧
    (∀ i,
      (indexedBalancedPair hP i).1.1.val =
        oldStubOwner profile (balancedPositionPair hP i).1.val ∧
      (indexedBalancedPair hP i).2.1.val =
        oldStubOwner profile (balancedPositionPair hP i).2.val) ∧
    (∀ i,
      (indexedBalancedPair hP i).1.1.val ≠
        (indexedBalancedPair hP i).2.1.val) ∧
    (∀ i j (b c : Bool),
      (if b then (indexedBalancedPair hP i).2 else (indexedBalancedPair hP i).1) =
        (if c then (indexedBalancedPair hP j).2 else (indexedBalancedPair hP j).1) →
      i = j ∧ b = c) ∧
    (∀ i,
      forgetIndexedClause
        (indexedPairClause F (indexedBalancedPair hP i) i.val) =
      positionalPairClause profile F
        ((balancedPositionPair hP i).1.val, (balancedPositionPair hP i).2.val) i.val) ∧
    (∀ i, (indexedPairClause F (indexedBalancedPair hP i) i.val).Nodup) ∧
    (indexedPairClauseFamily F (balancedPositionPair hP)).length = P := by
  have hNoReuse := balancedPositionPair_noReuse hP
  exact solution F (balancedPositionPair hP) hDifferent hNoReuse

#print axioms _root_.solution
#print axioms balanced_positional_lift
private theorem old_stub_owner_eq_of_known_occurrence
    (profile : List Nat) (p v : Nat) (hp : p < profile.sum)
    (hmem : (v, p) ∈ oldStubsByBlock profile) :
    oldStubOwner profile p = v := by
  have howner := old_stub_owner_mem profile p hp
  exact (old_stub_owner_unique profile v (oldStubOwner profile p) p hmem howner).symm

private theorem owner_111_zero :
    oldStubOwner [1, 1, 1] 0 = 0 := by
  apply old_stub_owner_eq_of_known_occurrence
  · decide
  · decide

private theorem owner_111_two :
    oldStubOwner [1, 1, 1] 2 = 2 := by
  apply old_stub_owner_eq_of_known_occurrence
  · decide
  · decide

/-- Symmetric profile [1,1,1]: the balanced single pair maps to two
distinct indexed old stubs, with its clause index and projected clause intact. -/
theorem symmetric_111_indexed_bridge :
    ∃ pair : Fin 1 → IndexedOldStub [1, 1, 1] × IndexedOldStub [1, 1, 1],
      Function.Injective pair ∧
      (∀ i, (pair i).1.1.val ≠ (pair i).2.1.val) ∧
      (∀ i, forgetIndexedClause
          (indexedPairClause 3 (pair i) i.val) =
        positionalPairClause [1, 1, 1] 3
          ((balancedPositionPair (by decide : 1 ≤ ([1, 1, 1].sum) / 2) i).1.val,
           (balancedPositionPair (by decide : 1 ≤ ([1, 1, 1].sum) / 2) i).2.val) i.val) ∧
      (indexedPairClauseFamily 3
        (balancedPositionPair (by decide : 1 ≤ ([1, 1, 1].sum) / 2))).length = 1 := by
  have hDifferent : ∀ i : Fin 1,
      oldStubOwner [1, 1, 1]
          (balancedPositionPair (by decide : 1 ≤ ([1, 1, 1].sum) / 2) i).1.val ≠
        oldStubOwner [1, 1, 1]
          (balancedPositionPair (by decide : 1 ≤ ([1, 1, 1].sum) / 2) i).2.val := by
    intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst i
    simp [balancedPositionPair, owner_111_zero, owner_111_two]
  obtain ⟨_, _, _, hInjective, _, hOwnerDiff, _, hClause, _, hLength⟩ :=
    balanced_positional_lift [1, 1, 1] 1 3 (by decide) hDifferent
  exact ⟨indexedBalancedPair (by decide), hInjective, hOwnerDiff,
    hClause, by simpa using hLength⟩

private def nonfirstDominantPositions (i : Fin 2) : Fin 6 × Fin 6 :=
  if i.val = 0 then
    (⟨0, by decide⟩, ⟨1, by decide⟩)
  else
    (⟨5, by decide⟩, ⟨2, by decide⟩)

private theorem owner_141_zero :
    oldStubOwner [1, 4, 1] 0 = 0 := by
  apply old_stub_owner_eq_of_known_occurrence
  · decide
  · decide

private theorem owner_141_one :
    oldStubOwner [1, 4, 1] 1 = 1 := by
  apply old_stub_owner_eq_of_known_occurrence
  · decide
  · decide

private theorem owner_141_two :
    oldStubOwner [1, 4, 1] 2 = 1 := by
  apply old_stub_owner_eq_of_known_occurrence
  · decide
  · decide

private theorem owner_141_five :
    oldStubOwner [1, 4, 1] 5 = 2 := by
  apply old_stub_owner_eq_of_known_occurrence
  · decide
  · decide

private theorem nonfirstDominantPositions_different :
    ∀ i : Fin 2,
      oldStubOwner [1, 4, 1] (nonfirstDominantPositions i).1.val ≠
        oldStubOwner [1, 4, 1] (nonfirstDominantPositions i).2.val := by
  intro i
  by_cases hi : i.val = 0
  · simp [nonfirstDominantPositions, hi, owner_141_zero, owner_141_one]
  · simp [nonfirstDominantPositions, hi, owner_141_five, owner_141_two]

private theorem nonfirstDominantPositions_noReuse :
    ∀ i j (b c : Bool),
      (if b then (nonfirstDominantPositions i).2 else (nonfirstDominantPositions i).1) =
        (if c then (nonfirstDominantPositions j).2 else (nonfirstDominantPositions j).1) →
      i = j ∧ b = c := by
  intro i j b c h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    simp [nonfirstDominantPositions] at h ⊢ <;> omega

/-- Non-first dominant profile [1,4,1]: both non-dominant old stubs are
paired into distinct indexed occurrences of the middle group. -/
theorem nonfirst_dominant_141_indexed_bridge :
    ∃ pair : Fin 2 → IndexedOldStub [1, 4, 1] × IndexedOldStub [1, 4, 1],
      Function.Injective pair ∧
      (∀ i, (pair i).1.1.val ≠ (pair i).2.1.val) ∧
      Fintype.card (IndexedOldStub [1, 4, 1]) = 6 ∧
      (indexedPairClauseFamily (profile := [1, 4, 1]) (P := 2) 3
        nonfirstDominantPositions).length = 2 := by
  obtain ⟨hCard, _, _, hInjective, _, hDifferent, _, _, _, hLength⟩ :=
    solution (profile := [1, 4, 1]) (P := 2) 3
      nonfirstDominantPositions nonfirstDominantPositions_different
      nonfirstDominantPositions_noReuse
  exact ⟨indexedPairFromPositions nonfirstDominantPositions, hInjective,
    hDifferent, by simpa using hCard, by simpa using hLength⟩

/-- Zero profile [0,0]: the indexed occurrence map and pairing family are
empty, so the index bridge preserves the exact zero capacity. -/
theorem zero_00_indexed_bridge :
    Fintype.card (IndexedOldStub [0, 0]) = 0 ∧
      (indexedPairClauseFamily (profile := [0, 0]) (P := 0) 3
        (fun i : Fin 0 => (Fin.elim0 i : Fin 0 × Fin 0))).length = 0 := by
  have hDifferent : ∀ i : Fin 0,
      oldStubOwner [0, 0] ((Fin.elim0 i : Fin 0 × Fin 0).1).val ≠
        oldStubOwner [0, 0] ((Fin.elim0 i : Fin 0 × Fin 0).2).val := by
    intro i
    exact Fin.elim0 i
  have hNoReuse : ∀ i j (b c : Bool),
      (if b then (Fin.elim0 i : Fin 0 × Fin 0).2 else (Fin.elim0 i : Fin 0 × Fin 0).1) =
        (if c then (Fin.elim0 j : Fin 0 × Fin 0).2 else (Fin.elim0 j : Fin 0 × Fin 0).1) →
      i = j ∧ b = c := by
    intro i
    exact Fin.elim0 i
  obtain ⟨hCard, _, _, _, _, _, _, _, _, hLength⟩ :=
    solution (profile := [0, 0]) (P := 0) 3
      (fun i : Fin 0 => (Fin.elim0 i : Fin 0 × Fin 0)) hDifferent hNoReuse
  exact ⟨by simpa using hCard, by simpa using hLength⟩

#print axioms symmetric_111_indexed_bridge
#print axioms nonfirst_dominant_141_indexed_bridge
#print axioms zero_00_indexed_bridge
