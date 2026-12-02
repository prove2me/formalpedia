-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.corner_matrix_right_translate
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:18:47.2904+00:00
-- url     : https://prove2.me/submissions/6fb801a7-b0fb-4be9-ac2b-9c5c643f19ac

import Definitions.hex_4f.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixFirstLineZero
import Definitions.hex_5e.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixRightTranslate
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
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBG
variable {k r : ℕ}
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (γ n0 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (hn0 : n0 ∈ C3.N0set k r z') : Zhat k r z z' (γ * n0) = Zhat k r z z' γ  := by
  obtain ⟨_, h1, h2, _⟩ := hn0
  funext a b
  have hf : n0 *ᵥ fvec k r z' b = fvec k r z' b := by
    unfold fvec
    split_ifs with h
    · exact h1 _
    · exact h2
  show herm (Hpk k r) ((γ * n0) *ᵥ fvec k r z' b) (fvec k r z a) = herm (Hpk k r) (γ *ᵥ fvec k r z' b) (fvec k r z a)
  rw [← Matrix.mulVec_mulVec, hf]

