-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.mid_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:56:30.494462+00:00
-- url     : https://prove2.me/submissions/c763f30b-71f8-49e4-a0fc-cd237841adac

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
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
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}
theorem _root_.solution {ρ ρ' : M.Ty P} (hne : ρ' ≠ ρ) {B : A} (hB : ∀ f, Commute (d.κ f) B) :
    Pj d ρ' * B * Pj d ρ = 0  := by
  have e : Pj d ρ' * Pj d ρ = 0 := by
    unfold Pj
    rw [← map_mul, ← map_zero d.κ]
    congr 1
    funext x
    simp only [Pi.mul_apply, Pi.zero_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    all_goals simp
  have c : Commute (Pj d ρ') B := by unfold Pj; exact hB _
  rw [c.eq, mul_assoc, e, mul_zero]

