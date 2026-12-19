-- Prove2me | solution 1 for P06_BalancedIndexedStubPairing
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T17:34:34.577998+00:00
-- url     : https://prove2.me/submissions/528b290f-b995-476f-a128-6159a98280e1

import Definitions.hex_f8.hex_93.Def_P06_BalancedIndexedStubPairingModel

private theorem position_indexed_stub_owner
    (profile : List Nat) (p : Fin profile.sum) :
    (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).1.val =
      P06BalancedIndexedPairing.oldStubOwner profile p.val := by
  exact P06BalancedIndexedPairing.indexedOldStubAt_owner profile p

private theorem position_indexed_stub_block_semantics
    (profile : List Nat) (p : Fin profile.sum) :
    ∃ b : P06BalancedIndexedPairing.OldStubBlock,
      b ∈ P06BalancedIndexedPairing.oldStubBlocks profile ∧
      b.varId = (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).1.val ∧
      b.size = profile.get (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).1 ∧
      p.val = b.start + (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).2.val := by
  let w := P06BalancedIndexedPairing.positionIndexedStubWitness profile p.val p.isLt
  exact ⟨w.block, w.blockMem, w.ownerEq, w.sizeEq.symm, w.positionEq⟩

/-- The balanced positional schedule, transported to the original profile
indices and local occurrence slots. Every endpoint is an actual old
occurrence; endpoint owners differ within each pair; and no endpoint is
reused. This is an occurrence-matching theorem, not a full CNF completion. -/
theorem solution
    (profile : List Nat) (D d P : Nat)
    (hD : D = profile.sum)
    (hP : P ≤ D / 2)
    (hMax : ∀ n, n ∈ profile → n ≤ d)
    (hBalanced : d ≤ (D + 1) / 2) :
    Function.Bijective (P06BalancedIndexedPairing.positionIndexedStubEquiv profile) ∧
    (∀ p, (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).1.val =
      P06BalancedIndexedPairing.oldStubOwner profile p.val) ∧
    (∀ p, ∃ b : P06BalancedIndexedPairing.OldStubBlock,
      b ∈ P06BalancedIndexedPairing.oldStubBlocks profile ∧
      b.varId = (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).1.val ∧
      b.size = profile.get (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).1 ∧
      p.val = b.start + (P06BalancedIndexedPairing.positionIndexedStubEquiv profile p).2.val) ∧
    (∃ pair : Fin P → P06BalancedIndexedPairing.IndexedOldStub profile ×
        P06BalancedIndexedPairing.IndexedOldStub profile,
      pair = (fun i =>
        P06BalancedIndexedPairing.balancedIndexedPair profile D P hD hP i) ∧
      Function.Injective pair ∧
      (∀ i, (pair i).1.1.val ≠ (pair i).2.1.val) ∧
      (∀ i j (b c : Bool),
        (if b then (pair i).2 else (pair i).1) =
          (if c then (pair j).2 else (pair j).1) →
        i = j ∧ b = c)) := by
  have hSchedule := P06BalancedIndexedPairing.antipodal_old_stub_pair_schedule
    profile D d P hD hP hMax hBalanced
  let pair : Fin P → P06BalancedIndexedPairing.IndexedOldStub profile ×
      P06BalancedIndexedPairing.IndexedOldStub profile :=
    fun i => P06BalancedIndexedPairing.balancedIndexedPair profile D P hD hP i
  refine ⟨(P06BalancedIndexedPairing.positionIndexedStubEquiv profile).bijective,
    ?_, ?_, pair, rfl, ?_, ?_, ?_⟩
  · intro p
    exact position_indexed_stub_owner profile p
  · intro p
    exact position_indexed_stub_block_semantics profile p
  · intro i j hij
    have hfirst := congrArg Prod.fst hij
    have hpos := P06BalancedIndexedPairing.indexedOldStubAt_injective profile hfirst
    apply Fin.ext
    exact congrArg (fun p : Fin profile.sum => p.val) hpos
  · intro i
    have hi := hSchedule.1 i i.isLt
    intro hEq
    have hOwners := hEq
    simp only [pair, P06BalancedIndexedPairing.balancedIndexedPair] at hOwners
    have hOwnerEq : P06BalancedIndexedPairing.oldStubOwner profile i.val =
        P06BalancedIndexedPairing.oldStubOwner profile (i.val + (D + 1) / 2) := by
      calc
        P06BalancedIndexedPairing.oldStubOwner profile i.val =
            (P06BalancedIndexedPairing.indexedOldStubAt profile
              ⟨i.val, by simpa [hD] using hi.1⟩).1.val :=
          (P06BalancedIndexedPairing.indexedOldStubAt_owner profile
            ⟨i.val, by simpa [hD] using hi.1⟩).symm
        _ = (P06BalancedIndexedPairing.indexedOldStubAt profile
            ⟨i.val + (D + 1) / 2, by simpa [hD] using hi.2.1⟩).1.val := hOwners
        _ = P06BalancedIndexedPairing.oldStubOwner profile (i.val + (D + 1) / 2) :=
          P06BalancedIndexedPairing.indexedOldStubAt_owner profile
            ⟨i.val + (D + 1) / 2, by simpa [hD] using hi.2.1⟩
    exact hi.2.2 hOwnerEq
  · intro i j b c heq
    have hpos :
        (if b then (pair i).2 else (pair i).1) =
          (if c then (pair j).2 else (pair j).1) := heq
    cases b <;> cases c
    · simp [pair, P06BalancedIndexedPairing.balancedIndexedPair] at hpos
      have hfin := P06BalancedIndexedPairing.indexedOldStubAt_injective profile hpos
      have hval : i.val = j.val :=
        congrArg (fun p : Fin profile.sum => p.val) hfin
      exact ⟨Fin.ext hval, rfl⟩
    · simp [pair, P06BalancedIndexedPairing.balancedIndexedPair] at hpos
      have hfin := P06BalancedIndexedPairing.indexedOldStubAt_injective profile hpos
      have hImpossible : i.val = j.val + (D + 1) / 2 :=
        congrArg (fun p : Fin profile.sum => p.val) hfin
      have hbad : i.val < (D + 1) / 2 := by omega
      omega
    · simp [pair, P06BalancedIndexedPairing.balancedIndexedPair] at hpos
      have hfin := P06BalancedIndexedPairing.indexedOldStubAt_injective profile hpos
      have hImpossible : i.val + (D + 1) / 2 = j.val :=
        congrArg (fun p : Fin profile.sum => p.val) hfin
      have hbad : j.val < (D + 1) / 2 := by omega
      omega
    · simp [pair, P06BalancedIndexedPairing.balancedIndexedPair] at hpos
      have hfin := P06BalancedIndexedPairing.indexedOldStubAt_injective profile hpos
      have hval : i.val + (D + 1) / 2 = j.val + (D + 1) / 2 :=
        congrArg (fun p : Fin profile.sum => p.val) hfin
      exact ⟨Fin.ext (by omega), rfl⟩

#print axioms solution
