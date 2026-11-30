-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx7.DD_eval_b
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T06:40:43.184129+00:00
-- url     : https://prove2.me/submissions/2667ba92-f7ca-44ff-9d83-dd1d93b09f39

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_28.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingConstantEqNablaStar
import Definitions.hex_39.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightedSumDifferenceIdentity
import Theorems.hex_9f.hex_ff.Thm_Formalism_FourierDecayAlt_P_Mx7_DD_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx7
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset Polynomial
noncomputable section
namespace Formalism.FourierDecayAlt.P.Mx7
theorem _root_.solution (s : Finset ℕ) (ρ : ℕ → ℂ) (c : ℂ) (q1 : ℂ[X]) (N M : ℕ → ℂ) (l : ℕ) (hl : l ∈ s) :
    (DD s ρ c q1 N M).eval (-(ρ l + 1)) =
    c * q1.eval (-(ρ l + 1)) -
      N l * ((∏ j ∈ s, (-(ρ l + 1) + ρ j)) * ∏ j ∈ s.erase l, (-(ρ l + 1) + (ρ j + 1))) := by
  rw [DD_eval]
  have z : ∏ j ∈ s, (-(ρ l + 1) + (ρ j + 1)) = 0 := Finset.prod_eq_zero hl (by ring)
  have z2 : (∑ m ∈ s, M m * ((∏ j ∈ s.erase m, (-(ρ l + 1) + ρ j)) * ∏ j ∈ s, (-(ρ l + 1) + (ρ j + 1)))) = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [z]; ring)
  have z3 : (∑ m ∈ s, N m * ((∏ j ∈ s, (-(ρ l + 1) + ρ j)) * ∏ j ∈ s.erase m, (-(ρ l + 1) + (ρ j + 1)))) =
      N l * ((∏ j ∈ s, (-(ρ l + 1) + ρ j)) * ∏ j ∈ s.erase l, (-(ρ l + 1) + (ρ j + 1))) := by
    apply Finset.sum_eq_single l
    · intro j _ hj
      rw [Finset.prod_eq_zero (s := s.erase j) (i := l) (Finset.mem_erase.2 ⟨fun h => hj h.symm, hl⟩) (by ring)]; ring
    · intro h; exact absurd hl h
  rw [z2, z3, add_zero]
end Formalism.FourierDecayAlt.P.Mx7
