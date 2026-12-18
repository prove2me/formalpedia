-- Prove2me | solution 1 for ComposedInstrumentToy.witnessOutsideClass
-- status  : ACCEPTED   (prove)
-- author  : @zangetsu
-- created : 2026-12-18T01:47:01.769936+00:00
-- url     : https://prove2.me/submissions/d17f320b-d8d3-4e07-8d4b-5b2ace9d9005

-- Generated from ComposedInstrumentToy.lean: solution for ComposedInstrumentToy.witnessOutsideClass by skeleton subtraction
-- (Def-material, def-embedded, and other Node spans deleted; 0 inline helper(s) kept).
-- Target hoisted out of its namespace as top-level `solution` with 'open ComposedInstrumentToy in'.
import Mathlib.Tactic
import Definitions.hex_64.hex_9f.Def_ComposedInstrumentToy
import Definitions.hex_69.hex_c5.Def_UniversalToy
import Definitions.hex_d1.hex_42.Def_ExtrapolationToy
import Definitions.hex_5d.hex_08.Def_Flattening

/-!
# ComposedInstrumentToy — the mint-leg's kernel receipt: a COMPOSED toy instrument

ROOM AH (the mint-leg's receipt). This file composes THREE banked shapes into
ONE finite-model instrument, carrying each member's axiom grade forward (never
averaged, Fig 13 :36-39):

  1. UNIVERSAL PROPERTY OVER A FINITE CLASS — UniversalToy's uniform forall-lambda
     over the 8 oracles of the Flattening toy. The banked object
     `UniversalToy.universalProof : ∀ O : Q3 → Bool, Fall O` is carried forward
     unchanged, and its 8 oracles are reused to index an 8-element class of
     sample masks (the objects of Q).
  2. NON-PRODUCING VERIFIER — the checker that validates a supplied proof object
     but has NO operation that authors one (UniversalToy's verifier seat).
  3. CONCRETE VIOLATING WITNESS — ExtrapolationToy's generalization gap at the
     specific point: at the x = 6-only subsample the learner's true error is 4,
     strictly above the class optimum 2.

CONCRETELY, the four required deliverables:
  - a property `Q` over a finite class of objects (here: subsample masks):
    `Q S := trueErr toyTarget (uniLearner toyTarget S) ≤ 2` — "the universal
    learner achieves the class optimum";
  - a UNIVERSAL proof of Q for every member of the class
    (`qUniversal : ∀ i : Fin 8, Q (honestMask i)`), by ONE `decide` on the
    forall statement (Run 1478 / ExtrapolationToy lesson);
  - a FIXED object `witnessS` (subsample on x = 6 only) whose behavior VIOLATES
    Q (`qViolated : ¬ Q witnessS`), checked concretely by `decide` and matched to
    the banked `ExtrapolationToy.partial_slack_real`;
  - a VERIFIER that checks the violation WITHOUT producing the universal proof:
    `verifierCheckUniversal` only APPLIES a supplied object (no constructor),
    and `verifierCheckViolation` checks the witness by direct computation.

THE COMPOSITION (one instrument, three inherited seats):
  `composedInstrument` packages the universal universal (slot (ii) shape), the
  violation (slot (iii) shape) and the non-producing verifier (slot (viii)
  shape) into one theorem, with the witness proved OUTSIDE the finite class.

GRADE: TOY / finite model only. This certifies the SHAPE of the mint-leg at the
toy grade. It is NOT the general-grade slot (ii) universal proof (R3 stays
OWED), NOT a P = NP / P != NP claim, and NOT a circuit lower bound. The kernel
is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.defProp false

namespace ComposedInstrumentToy

open UniversalToy
open ExtrapolationToy

/-! ### 0. The banked pieces, carried forward unchanged -/







/-! ### 1. The property Q over the finite class of objects -/



/-! ### 2. THE UNIVERSAL PROOF: Q for every member of the finite class -/



/-! ### 3. THE FIXED VIOLATING OBJECT -/







end ComposedInstrumentToy

open UniversalToy
open ExtrapolationToy

open ComposedInstrumentToy in
/-- **THE WITNESS IS OUTSIDE THE FINITE CLASS.** Every `honestMask i` reveals
point 0 (true), while `witnessS` reveals only point 6 (so it is false at 0).
Hence the violator is outside the universally-certified class: there is no
contradiction between the universal proof and the violation — that is exactly
the natural-proofs/instrument shape, translated to toy scale. -/
theorem solution : ∀ i : Fin 8, violatingObject ≠ honestMask i := by
  intro i h
  have h0 := congrFun h (0 : Fin 7)
  simp [violatingObject, ExtrapolationToy.witnessS, honestMask] at h0

/-! ### 4. THE NON-PRODUCING VERIFIER -/







/-! ### 5. THE COMPOSED INSTRUMENT (capstone) -/





/-! ### THE AXIOM AUDIT (every new declaration audited at the file's bottom) -/



