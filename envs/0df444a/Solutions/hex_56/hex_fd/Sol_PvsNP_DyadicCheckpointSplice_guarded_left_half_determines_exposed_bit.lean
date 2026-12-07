-- Prove2me | solution 1 for PvsNP.DyadicCheckpointSplice.guarded_left_half_determines_exposed_bit
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T11:13:02.543449+00:00
-- url     : https://prove2.me/submissions/ac62d431-efeb-4db8-8286-8a2965decf2b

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


set_option autoImplicit false

namespace PvsNP.DyadicCheckpointSplice

variable {S : Type} {half : S → S}

private theorem run_at_split (seed : S) (first count : ℕ) :
    ((fullStep half)^[first+count]) seed =
      ((fullStep half)^[count]) (((fullStep half)^[first]) seed) := by
  rw [Nat.add_comm first, Function.iterate_add_apply]

/-- On a true run every whole-block test is already satisfied. Only the
left half of the exposed block depends on the candidate. -/
theorem prefix_of_run_iff_left (cert : Certificate S half) (seed : S)
    (query : ℕ) (candidate : S) (depth first : ℕ)
    (lower : first ≤ query) (upper : query < first+2^depth) :
    prefixTests cert (fun i => ((fullStep half)^[i]) seed) query candidate depth first ↔
      cert.left query (((fullStep half)^[query]) seed) candidate := by
  induction depth generalizing first with
  | zero =>
    have eq : query = first := by simp at upper; omega
    subst query
    rfl
  | succ depth ih =>
    by_cases inside : query < first+2^depth
    · simpa only [prefixTests, inside, if_true] using ih first lower inside
    · have beforeEnd : query < (first+2^depth)+2^depth := by
        rw [pow_succ, Nat.mul_two, ← Nat.add_assoc] at upper
        exact upper
      have sibling : cert.block depth first (((fullStep half)^[first]) seed)
          (((fullStep half)^[first+2^depth]) seed) := by
        rw [run_at_split]
        exact block_of_run cert depth first _
      simpa only [prefixTests, inside, if_false, sibling, true_and] using
        ih (first+2^depth) (by omega) beforeEnd

/-- Boundary and midpoint guards are checked on genuine half steps.
Composition takes place when all three interfaces satisfy their guards. -/
structure GuardedCertificate (S : Type) (half : S → S) where
  boundaryGuard : ℕ → S → Prop
  midpointGuard : ℕ → S → Prop
  left : ℕ → S → S → Prop
  right : ℕ → S → S → Prop
  block : ℕ → ℕ → S → S → Prop
  stepLeft : ∀ i x, boundaryGuard i x → left i x (half x) ∧ midpointGuard i (half x)
  stepRight : ∀ i x, midpointGuard i x → right i x (half x) ∧ boundaryGuard (i+1) (half x)
  joinHalf : ∀ i x y z, boundaryGuard i x → midpointGuard i y → boundaryGuard (i+1) z →
    left i x y → right i y z → block 0 i x z
  joinBlock : ∀ d i x y z, boundaryGuard i x → boundaryGuard (i+2^d) y →
    boundaryGuard ((i+2^d)+2^d) z →
    block d i x y → block d (i+2^d) y z → block (d+1) i x z

/-- Including the exit guard in each summary supplies the entry guard
of the next summary during composition. -/
def GuardedCertificate.totalize (cert : GuardedCertificate S half) : Certificate S half where
  left i x y := cert.boundaryGuard i x → cert.left i x y ∧ cert.midpointGuard i y
  right i x y := cert.midpointGuard i x → cert.right i x y ∧ cert.boundaryGuard (i+1) y
  block d i x y := cert.boundaryGuard i x → cert.block d i x y ∧
    cert.boundaryGuard (i+2^d) y
  genuineLeft := cert.stepLeft
  genuineRight := cert.stepRight
  joinHalf i x y z first second start := by
    have middle := first start
    have last := second middle.2
    exact ⟨cert.joinHalf i x y z start middle.2 last.2 middle.1 last.1, by simpa using last.2⟩
  joinBlock d i x y z first second start := by
    have middle := first start
    have last := second middle.2
    refine ⟨cert.joinBlock d i x y z start middle.2 last.2 middle.1 last.1, ?_⟩
    simpa only [pow_succ, Nat.mul_two, Nat.add_assoc] using last.2

theorem GuardedCertificate.boundary_of_run (cert : GuardedCertificate S half) (seed : S)
    (start : cert.boundaryGuard 0 seed) (query : ℕ) :
    cert.boundaryGuard query (((fullStep half)^[query]) seed) := by
  induction query with
  | zero => exact start
  | succ query ih =>
    rw [Function.iterate_succ_apply']
    exact (cert.stepRight query _ (cert.stepLeft query _ ih).2).2

/-- A single guarded relation on the exposed block answers the bit query.
The other interval relations are only used in the soundness argument. -/
theorem guarded_left_resolves_bit (cert : GuardedCertificate S half) (seed : S)
    (start : cert.boundaryGuard 0 seed) (depth query : ℕ) (before : query < 2^depth)
    (candidate : Bool → S) (answer : Bool)
    (genuine : candidate answer = half (((fullStep half)^[query]) seed))
    (good : S → Prop)
    (complete : ∀ endState, cert.block depth 0 seed endState →
      cert.boundaryGuard (2^depth) endState → good endState)
    (wrong : ¬good (((fullStep half)^[2^depth-(query+1)]) (half (candidate (!answer)))))
    (bit : Bool) :
    (cert.left query (((fullStep half)^[query]) seed) (candidate bit) ∧
      cert.midpointGuard query (candidate bit)) ↔ bit = answer := by
  have totalSound (endState : S) (admitted : cert.totalize.block depth 0 seed endState) :
      good endState := by
    have result := admitted start
    exact complete _ result.1 (by simpa using result.2)
  have runGuard := cert.boundary_of_run seed start query
  calc
    _ ↔ cert.totalize.left query (((fullStep half)^[query]) seed) (candidate bit) :=
      ⟨fun accepted _ => accepted, fun accepted => accepted runGuard⟩
    _ ↔ prefixTests cert.totalize (fun i => ((fullStep half)^[i]) seed) query
        (candidate bit) depth 0 :=
      (prefix_of_run_iff_left cert.totalize seed query (candidate bit) depth 0
        (Nat.zero_le _) (by simpa using before)).symm
    _ ↔ bit = answer :=
      prefix_resolves_midpoint_bit cert.totalize seed (fun i => ((fullStep half)^[i]) seed)
        depth query before rfl (fun _ _ => rfl) candidate answer genuine good totalSound wrong bit

/-- If the left summary promises the midpoint guard at every admitted
endpoint, even that guard need not be queried. -/
theorem left_resolves_bit_of_endpoint_guard (cert : GuardedCertificate S half) (seed : S)
    (start : cert.boundaryGuard 0 seed) (depth query : ℕ) (before : query < 2^depth)
    (candidate : Bool → S) (answer : Bool)
    (genuine : candidate answer = half (((fullStep half)^[query]) seed))
    (good : S → Prop)
    (complete : ∀ endState, cert.block depth 0 seed endState →
      cert.boundaryGuard (2^depth) endState → good endState)
    (wrong : ¬good (((fullStep half)^[2^depth-(query+1)]) (half (candidate (!answer)))))
    (guardOfLeft : ∀ x y, cert.boundaryGuard query x → cert.left query x y →
      cert.midpointGuard query y) (bit : Bool) :
    cert.left query (((fullStep half)^[query]) seed) (candidate bit) ↔ bit = answer := by
  rw [← guarded_left_resolves_bit cert seed start depth query before candidate answer
    genuine good complete wrong bit]
  exact ⟨fun admitted => ⟨admitted, guardOfLeft _ _ (cert.boundary_of_run seed start query) admitted⟩,
    And.left⟩

/-- If guards encode the actual trajectory, the raw interval relations
can all be uninformative even when their guarded versions prove safety. -/
def exactRunGuard (half : S → S) (seed : S) : GuardedCertificate S half where
  boundaryGuard i x := x = ((fullStep half)^[i]) seed
  midpointGuard i x := x = half (((fullStep half)^[i]) seed)
  left _ _ _ := True
  right _ _ _ := True
  block _ _ _ _ := True
  stepLeft _ _ h := ⟨trivial, congrArg half h⟩
  stepRight i x h := by
    change x = half (((fullStep half)^[i]) seed) at h
    refine ⟨trivial, ?_⟩
    rw [h, Function.iterate_succ_apply']
    rfl
  joinHalf _ _ _ _ _ _ _ _ _ := trivial
  joinBlock _ _ _ _ _ _ _ _ _ _ := trivial

theorem exactRunGuard_terminal_of_actual (seed : S) (depth : ℕ) (good : S → Prop)
    (actual : good (((fullStep half)^[2^depth]) seed)) (endState : S)
    (eligible : (exactRunGuard half seed).boundaryGuard (2^depth) endState) :
    good endState := by
  change endState = ((fullStep half)^[2^depth]) seed at eligible
  simpa [eligible] using actual

#print axioms guarded_left_resolves_bit
#print axioms left_resolves_bit_of_endpoint_guard
#print axioms exactRunGuard_terminal_of_actual

end PvsNP.DyadicCheckpointSplice

theorem solution {S : Type} (half : S → S)
    (boundaryGuard midpointGuard : ℕ → S → Prop)
    (left right : ℕ → S → S → Prop) (block : ℕ → ℕ → S → S → Prop)
    (stepLeft : ∀ i x, boundaryGuard i x → left i x (half x) ∧ midpointGuard i (half x))
    (stepRight : ∀ i x, midpointGuard i x → right i x (half x) ∧ boundaryGuard (i+1) (half x))
    (joinHalf : ∀ i x y z, boundaryGuard i x → midpointGuard i y → boundaryGuard (i+1) z →
      left i x y → right i y z → block 0 i x z)
    (joinBlock : ∀ d i x y z, boundaryGuard i x → boundaryGuard (i+2^d) y →
      boundaryGuard ((i+2^d)+2^d) z →
      block d i x y → block d (i+2^d) y z → block (d+1) i x z)
    (seed : S) (initial : boundaryGuard 0 seed) (depth query : ℕ) (before : query < 2^depth)
    (candidate : Bool → S) (answer : Bool)
    (genuine : candidate answer = half (((fun x => half (half x))^[query]) seed))
    (good : S → Prop)
    (sound : ∀ z, block depth 0 seed z → boundaryGuard (2^depth) z → good z)
    (wrong : ¬good (((fun x => half (half x))^[2^depth-(query+1)]) (half (candidate (!answer)))))
    (bit : Bool) :
    (left query (((fun x => half (half x))^[query]) seed) (candidate bit) ∧
      midpointGuard query (candidate bit)) ↔ bit = answer := by
  let cert : PvsNP.DyadicCheckpointSplice.GuardedCertificate S half :=
    ⟨boundaryGuard, midpointGuard, left, right, block, stepLeft, stepRight, joinHalf, joinBlock⟩
  exact PvsNP.DyadicCheckpointSplice.guarded_left_resolves_bit cert seed initial depth query before
    candidate answer genuine good sound wrong bit

#print axioms solution
