-- Prove2me | solution 1 for PvsNP.DyadicCheckpointSplice.dyadic_prefix_determines_exposed_bit
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T11:03:50.081956+00:00
-- url     : https://prove2.me/submissions/3427bcc5-c74c-4296-953b-ce0fd97757c6

import Mathlib

set_option autoImplicit false

namespace PvsNP.DyadicCheckpointSplice

def fullStep {S : Type} (half : S → S) : S → S := fun x => half (half x)

/-- At the bottom each block has two half-interval relations. Higher
blocks are indexed by their start and the log of their length. -/
structure Certificate (S : Type) (half : S → S) where
  left : ℕ → S → S → Prop
  right : ℕ → S → S → Prop
  block : ℕ → ℕ → S → S → Prop
  genuineLeft : ∀ i x, left i x (half x)
  genuineRight : ∀ i x, right i x (half x)
  joinHalf : ∀ i x y z, left i x y → right i y z → block 0 i x z
  joinBlock : ∀ depth i x y z,
    block depth i x y → block depth (i+2^depth) y z → block (depth+1) i x z

variable {S : Type} {half : S → S}

theorem block_of_run (cert : Certificate S half) (depth first : ℕ) (start : S) :
    cert.block depth first start (((fullStep half)^[2^depth]) start) := by
  induction depth generalizing first start with
  | zero =>
    simpa [fullStep] using
      cert.joinHalf first start (half start) (half (half start))
        (cert.genuineLeft first start) (cert.genuineRight first (half start))
  | succ depth ih =>
    rw [pow_succ, Nat.mul_two, Function.iterate_add_apply]
    exact cert.joinBlock depth first start _ _ (ih first start) (ih (first+2^depth) _)

/-- Inspect a completed left sibling when descending right. At the end
inspect the exposed block's first half. -/
def prefixTests (cert : Certificate S half) (boundary : ℕ → S) (query : ℕ) (candidate : S) :
    ℕ → ℕ → Prop
  | 0, first => cert.left first (boundary first) candidate
  | depth+1, first =>
    let middle := first+2^depth
    if query < middle then prefixTests cert boundary query candidate depth first
    else cert.block depth first (boundary first) (boundary middle) ∧
      prefixTests cert boundary query candidate depth middle

def testedBoundaries (query : ℕ) : ℕ → ℕ → List ℕ
  | 0, first => [first]
  | depth+1, first =>
    let middle := first+2^depth
    if query < middle then testedBoundaries query depth first
    else first :: middle :: testedBoundaries query depth middle

theorem testedBoundaries_length (query depth first : ℕ) :
    (testedBoundaries query depth first).length ≤ 2*depth+1 := by
  induction depth generalizing first with
  | zero => simp [testedBoundaries]
  | succ depth ih =>
    rw [testedBoundaries]
    split
    · have bound := ih first
      omega
    · have bound := ih (first+2^depth)
      simp only [List.length_cons]
      omega

theorem prefixTests_agree (cert : Certificate S half) (left right : ℕ → S)
    (query : ℕ) (candidate : S) (depth first : ℕ)
    (same : ∀ i ∈ testedBoundaries query depth first, left i = right i) :
    prefixTests cert left query candidate depth first ↔
      prefixTests cert right query candidate depth first := by
  induction depth generalizing first with
  | zero =>
    simp [prefixTests, same first (by simp [testedBoundaries])]
  | succ depth ih =>
    by_cases inside : query < first+2^depth
    · simp only [prefixTests, inside, if_true]
      exact ih first (by simpa only [testedBoundaries, inside, if_true] using same)
    · simp only [prefixTests, inside, if_false]
      simp only [testedBoundaries, inside, if_false, List.mem_cons] at same
      rw [same first (Or.inl rfl), same (first+2^depth) (Or.inr (Or.inl rfl))]
      exact and_congr_right (fun _ =>
        ih (first+2^depth) (fun i hi => same i (Or.inr (Or.inr hi))))

/-- If a candidate passes the prefix tests, its genuine suffix produces a
pair accepted by the root relation. -/
theorem splice_suffix (cert : Certificate S half) (boundary : ℕ → S) (query : ℕ)
    (candidate : S) (depth first : ℕ) (left : first ≤ query) (right : query < first+2^depth)
    (accepted : prefixTests cert boundary query candidate depth first) :
    cert.block depth first (boundary first)
      (((fullStep half)^[first+2^depth-(query+1)]) (half candidate)) := by
  induction depth generalizing first with
  | zero =>
    have same : query = first := by simp at right; omega
    subst query
    simp only [prefixTests] at accepted
    simpa using cert.joinHalf first (boundary first) candidate (half candidate)
      accepted (cert.genuineRight first candidate)
  | succ depth ih =>
    have endTime : first+2^(depth+1) = (first+2^depth)+2^depth := by
      rw [pow_succ, Nat.mul_two, Nat.add_assoc]
    by_cases inside : query < first+2^depth
    · have localTest : prefixTests cert boundary query candidate depth first := by
        simpa only [prefixTests, inside, if_true] using accepted
      have leftRun := ih first left inside localTest
      have tail := block_of_run cert depth (first+2^depth)
        (((fullStep half)^[first+2^depth-(query+1)]) (half candidate))
      have remaining : first+2^(depth+1)-(query+1) =
          2^depth+(first+2^depth-(query+1)) := by omega
      rw [remaining, Function.iterate_add_apply]
      exact cert.joinBlock depth first _ _ _ leftRun tail
    · have pair : cert.block depth first (boundary first) (boundary (first+2^depth)) ∧
          prefixTests cert boundary query candidate depth (first+2^depth) := by
        simpa only [prefixTests, inside, if_false] using accepted
      rw [endTime] at right ⊢
      exact cert.joinBlock depth first _ _ _ pair.1
        (ih (first+2^depth) (by omega) right pair.2)

theorem actual_prefix_passes (cert : Certificate S half) (seed : S) (query depth first : ℕ)
    (left : first ≤ query) (right : query < first+2^depth) :
    prefixTests cert (fun i => ((fullStep half)^[i]) seed) query
      (half (((fullStep half)^[query]) seed)) depth first := by
  induction depth generalizing first with
  | zero =>
    have same : query = first := by simp at right; omega
    subst query
    exact cert.genuineLeft first (((fullStep half)^[first]) seed)
  | succ depth ih =>
    by_cases inside : query < first+2^depth
    · simpa only [prefixTests, inside, if_true] using ih first left inside
    · simp only [prefixTests, inside, if_false]
      constructor
      · rw [Nat.add_comm first, Function.iterate_add_apply]
        exact block_of_run cert depth first (((fullStep half)^[first]) seed)
      · have before : query < (first+2^depth)+2^depth := by
          rw [pow_succ, Nat.mul_two, ← Nat.add_assoc] at right
          exact right
        exact ih (first+2^depth) (by omega) before

/-- A flipped bit cannot pass the logarithmic prefix test if its genuine
suffix would violate the root conclusion. -/
theorem prefix_resolves_midpoint_bit (cert : Certificate S half) (seed : S)
    (boundary : ℕ → S) (depth query : ℕ) (before : query < 2^depth)
    (init : boundary 0 = seed)
    (known : ∀ i ∈ testedBoundaries query depth 0, boundary i = ((fullStep half)^[i]) seed)
    (candidate : Bool → S) (answer : Bool)
    (genuine : candidate answer = half (((fullStep half)^[query]) seed))
    (good : S → Prop)
    (complete : ∀ endState, cert.block depth 0 seed endState → good endState)
    (wrong : ¬good (((fullStep half)^[2^depth-(query+1)]) (half (candidate (!answer)))))
    (bit : Bool) :
    prefixTests cert boundary query (candidate bit) depth 0 ↔ bit = answer := by
  constructor
  · intro accepted
    by_contra different
    have flip : bit = !answer := by cases bit <;> cases answer <;> simp_all
    subst bit
    have root := splice_suffix cert boundary query (candidate (!answer)) depth 0
      (Nat.zero_le _) (by simpa using before) accepted
    simp only [init, Nat.zero_add] at root
    exact wrong (complete _ root)
  · rintro rfl
    rw [genuine]
    exact (prefixTests_agree cert boundary (fun i => ((fullStep half)^[i]) seed) query
      (half (((fullStep half)^[query]) seed)) depth 0 known).mpr
        (actual_prefix_passes cert seed query depth 0 (Nat.zero_le _) (by simpa using before))

#print axioms block_of_run
#print axioms prefix_resolves_midpoint_bit

end PvsNP.DyadicCheckpointSplice

open PvsNP.DyadicCheckpointSplice

theorem solution {S : Type} (half : S → S)
    (left right : ℕ → S → S → Prop) (block : ℕ → ℕ → S → S → Prop)
    (genuineLeft : ∀ i x, left i x (half x))
    (genuineRight : ∀ i x, right i x (half x))
    (joinHalf : ∀ i x y z, left i x y → right i y z → block 0 i x z)
    (joinBlock : ∀ d i x y z,
      block d i x y → block d (i+2^d) y z → block (d+1) i x z)
    (seed : S) (boundary : ℕ → S)
    (known : ∀ i, boundary i = ((fun x => half (half x))^[i]) seed)
    (depth query : ℕ) (before : query < 2^depth)
    (candidate : Bool → S) (answer : Bool)
    (genuine : candidate answer = half (boundary query))
    (good : S → Prop)
    (complete : ∀ z, block depth 0 seed z → good z)
    (wrong : ¬good (((fun x => half (half x))^[2^depth-(query+1)]) (half (candidate (!answer)))))
    (bit : Bool) :
    let check : ℕ → ℕ → Prop := Nat.rec (fun first => left first (boundary first) (candidate bit))
      (fun d prior first =>
        if query < first+2^d then prior first
        else block d first (boundary first) (boundary (first+2^d)) ∧ prior (first+2^d))
    check depth 0 ↔ bit = answer := by
  let cert : Certificate S half :=
    ⟨left, right, block, genuineLeft, genuineRight, joinHalf, joinBlock⟩
  dsimp only
  have unfoldCheck (d : ℕ) :
      Nat.rec (motive := fun _ => ℕ → Prop)
        (fun first => left first (boundary first) (candidate bit))
        (fun d prior first =>
          if query < first+2^d then prior first
          else block d first (boundary first) (boundary (first+2^d)) ∧ prior (first+2^d)) d =
        fun first => prefixTests cert boundary query (candidate bit) d first := by
    induction d with
    | zero => rfl
    | succ d ih =>
      funext first
      change (if query < first+2^d then _ else _) = _
      simpa only [prefixTests, cert, ih]
  rw [unfoldCheck depth]
  have initial : boundary 0 = seed := known 0
  have goodCandidate : candidate answer = half (((fullStep half)^[query]) seed) := by
    rw [genuine, known]
    rfl
  exact prefix_resolves_midpoint_bit cert seed boundary depth query before initial
    (fun i _ => known i) candidate answer goodCandidate good complete wrong bit
