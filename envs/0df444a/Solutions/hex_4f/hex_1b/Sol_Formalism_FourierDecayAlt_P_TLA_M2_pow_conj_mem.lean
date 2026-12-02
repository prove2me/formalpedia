-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.pow_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:56:38.309298+00:00
-- url     : https://prove2.me/submissions/ee3bca66-5422-44bb-a6e4-0ca79808795c

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
theorem _root_.solution {st : Start A} {X φ τ Wi W : SlopeTestRemainingChoices S A}
    (hstep : ∀ M ∈ dSpan st X φ τ, Wi * M * W ∈ dSpan st X φ τ) (N : ℕ) {M : SlopeTestRemainingChoices S A}
    (hM : M ∈ dSpan st X φ τ) : Wi ^ N * M * W ^ N ∈ dSpan st X φ τ  := by
  induction N generalizing M with
  | zero => simpa using hM
  | succ n ih =>
    have h1 := ih (hstep M hM)
    have e : Wi ^ (n + 1) * M * W ^ (n + 1) = Wi ^ n * (Wi * M * W) * W ^ n := by
      rw [pow_succ Wi n, pow_succ' W n]; simp only [mul_assoc]
    rw [e]; exact h1

