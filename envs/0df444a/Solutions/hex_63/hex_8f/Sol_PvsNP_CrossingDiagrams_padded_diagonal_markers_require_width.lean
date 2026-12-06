-- Prove2me | solution 1 for PvsNP.CrossingDiagrams.padded_diagonal_markers_require_width
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T04:54:46.770454+00:00
-- url     : https://prove2.me/submissions/436ec8c6-f9fd-4793-a63a-e58f9945439d

import Mathlib

set_option autoImplicit false


/-- A row-major word has its sole marker in row `i` at the original slot
`i * N + i`. With at most `G` inserted blanks before any marker, this
bounds the width of a low-digit-first test for the padded marker set.
The split into low and high parts has radix `N`. -/
theorem solution {State : Type*} [Fintype State]
    (N G : ℕ) (positive : 0 < N) (idleBefore : Fin N → ℕ)
    (monotoneIdle : Monotone idleBefore) (idleBudget : ∀ i, idleBefore i ≤ G)
    (readLow : ℕ → State) (readsMarker : State → ℕ → Bool)
    (exact : ∀ low high : ℕ, low < N →
      (readsMarker (readLow low) high = true ↔
        ∃ i : Fin N, high * N + low = (i : ℕ) * N + (i : ℕ) + idleBefore i)) :
    N ≤ Fintype.card State * ((N - 1 + G) / N + 1) := by
  let shifted (i : Fin N) := (i : ℕ) + idleBefore i
  let slot (i : Fin N) := (i : ℕ) * N + shifted i
  let low (i : Fin N) := shifted i % N
  let high (i : Fin N) := slot i / N
  have shiftedStrict : StrictMono shifted := by
    intro i j earlier
    have counts := monotoneIdle earlier.le
    change (i : ℕ) < (j : ℕ) at earlier
    dsimp [shifted]
    omega
  have lowBound (i : Fin N) : low i < N := Nat.mod_lt _ positive
  have split (i : Fin N) : slot i = high i * N + low i := by
    have residue : slot i % N = low i := by
      simp [slot, low]
    simpa [high, Nat.mul_comm N (slot i / N), residue] using
      (Nat.div_add_mod (slot i) N).symm
  have gap {i j : Fin N} (earlier : i < j) : slot i + N < slot j := by
    have rowStep : (i : ℕ) + 1 ≤ (j : ℕ) := earlier
    have blocks := Nat.mul_le_mul_right N rowStep
    have offsets := shiftedStrict earlier
    rw [Nat.add_mul, Nat.one_mul] at blocks
    dsimp [slot]
    omega
  have marker (i : Fin N) : readsMarker (readLow (low i)) (high i) = true := by
    apply (exact (low i) (high i) (lowBound i)).mpr
    exact ⟨i, by simpa [slot, shifted, Nat.add_assoc] using (split i).symm⟩
  have low_of_same_state {i j : Fin N} (same : readLow (low i) = readLow (low j)) :
      low i = low j := by
    have atOtherLow : readsMarker (readLow (low j)) (high i) = true := by
      rw [← same]
      exact marker i
    obtain ⟨k, equation⟩ := (exact (low j) (high i) (lowBound j)).mp atOtherLow
    have otherSlot : high i * N + low j = slot k := by
      simpa [slot, shifted, Nat.add_assoc] using equation
    have inBlock := split i
    have kEqual : k = i := by
      rcases lt_trichotomy k i with earlier | equal | later
      · have separated := gap earlier
        have bound := lowBound i
        omega
      · exact equal
      · have separated := gap later
        have bound := lowBound j
        omega
    rw [kEqual] at otherSlot
    omega
  let code (i : Fin N) : State × Fin ((N - 1 + G) / N + 1) :=
    (readLow (low i), ⟨shifted i / N, by
      have bound : shifted i ≤ N - 1 + G := by
        have rowBound := i.isLt
        have blanks := idleBudget i
        dsimp [shifted]
        omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right bound)⟩)
  have unique : Function.Injective code := by
    intro i j equality
    have sameState : readLow (low i) = readLow (low j) := congrArg Prod.fst equality
    have sameBucket : shifted i / N = shifted j / N :=
      congrArg (fun value => (value.2 : ℕ)) equality
    have sameLow := low_of_same_state sameState
    change shifted i % N = shifted j % N at sameLow
    apply shiftedStrict.injective
    rw [← Nat.div_add_mod (shifted i) N, ← Nat.div_add_mod (shifted j) N,
      sameBucket, sameLow]
  simpa using Fintype.card_le_of_injective code unique

#print axioms solution
