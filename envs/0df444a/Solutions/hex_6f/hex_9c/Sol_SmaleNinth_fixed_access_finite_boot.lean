-- Prove2me | solution 1 for SmaleNinth.fixed_access_finite_boot
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:28:40.062248+00:00
-- url     : https://prove2.me/submissions/77a9c6bc-bf66-4a63-bb22-c8eabc6c895a

-- Adapted from OpenAI's CallablePublicDecision.lean (Apache-2.0).
import Definitions.hex_51.hex_b0.Def_OAILP_RAM_CallablePublicDecision
import Definitions.hex_d2.hex_09.Def_OAILP_RAM_RAMPolynomial
import Lean.Elab.Tactic.Omega

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open Polynomial

theorem solution {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : Fragment) [Fragment.FixedAccess f] (readout C E : ℕ) :
    ∃ (g : Fragment) (C' E' : ℕ), ∀ (m d : ℕ) (xs : List K) (z : Memory K),
      xs.length = m*d+m →
      f.Run (fun _ : K => True) (Odd.memory (start [] ([] : List K)).memory (start [m,d] xs).memory)
        (polyBound C E (m+d)) z →
      ∃ t, g.Run (fun _ : K => True) (start [m,d] xs).memory (polyBound C' E' (m+d)) t ∧
        t.data = z.data ∧ ∀ i ≤ readout, t.index i = z.index i := by
  let B := max f.localBudget readout
  let floor := Boot.lpTimeFloor B C E
  let P := fun _ : K => True
  let clock := Boot.twoDimBootPolynomial Boot.lpLength floor + Polynomial.C C * (X+1)^E
  refine ⟨Fragment.seq (.ofBlock (Boot.twoDimBoot Boot.lpLength floor)) f, clock.eval 1, clock.natDegree, ?_⟩
  intro m d xs z length run
  let cap := Boot.twoDimCap Boot.lpLength floor m d
  let base := max B (2*(m+d)+1)
  let initial := Odd.memory (start [] ([] : List K)).memory (start [m,d] xs).memory
  have enough : base + polyBound C E (m+d) ≤ cap := by
    have h := (Boot.twoDimCap_bounds Boot.lpLength (Boot.lpTimeFloor B C E) m d).1
    rw [Boot.lpTimeFloor_value] at h
    dsimp only [base, cap, floor]
    omega
  have bounds (j : ℕ) : initial.index j ≤ base := by
    apply le_trans _ (le_max_right B _)
    simpa [initial] using Odd.initial_index_bound [] [m,d] ([] : List K) xs j
  have scope : f.Scoped base := (Fragment.scoped_localBudget f).mono
    ((le_max_left _ _).trans (le_max_left B _))
  have clipped := run.trim scope bounds enough
  have dataLength : xs.length = Boot.lpLength.value (Boot.dimensions m d) := by
    change xs.length = m*d+m
    exact length
  obtain ⟨k, hk, boot⟩ := Boot.twoDimBoot_correct Boot.lpLength floor P m d xs dataLength
    (fun _ => True.intro) True.intro
  have packed : (start (Odd.finiteDims cap [] [m,d]) (Odd.finiteScalars [] xs)).memory =
      trimMemory cap initial :=
    congrArg State.memory (Odd.start_finite cap [] [m,d] ([] : List K) xs)
  have prefixRun := (Fragment.Run.ofBlock boot).mono hk
  change (Fragment.ofBlock (Boot.twoDimBoot Boot.lpLength floor)).Run P (start [m,d] xs).memory _
    (start (Odd.finiteDims cap [] [m,d]) (Odd.finiteScalars [] xs)).memory at prefixRun
  rw [packed] at prefixRun
  have time : (Boot.twoDimBootPolynomial Boot.lpLength floor).eval (m+d) + polyBound C E (m+d) ≤
      polyBound (clock.eval 1) clock.natDegree (m+d) := by
    have h := polynomial_eval_le_polyBound clock (m+d)
    simpa only [clock, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, polyBound] using h
  refine ⟨trimMemory cap z, (prefixRun.seq clipped).mono time, rfl, ?_⟩
  intro i hi
  have readoutBound : readout ≤ cap := (le_max_right _ _).trans
    ((le_max_left B _).trans ((Nat.le_add_right _ _).trans enough))
  simp [trimMemory, hi.trans readoutBound]
