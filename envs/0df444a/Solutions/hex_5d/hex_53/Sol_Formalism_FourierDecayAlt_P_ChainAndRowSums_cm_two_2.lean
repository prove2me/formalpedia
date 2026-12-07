-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.ChainAndRowSums.cm_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:42:04.010852+00:00
-- url     : https://prove2.me/submissions/ff23d783-f85b-49bb-a0c8-da91674e5e3e

import Definitions.hex_68.hex_16.Def_Formalism_HermitianCurvature_LatticeHerglotzBound
import Definitions.hex_60.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainAndRowSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ChainAndRowSums
open Formalism.FourierDecayAlt.crystallineComparison
theorem solution {W : Type} (Wd : Finset W) (c : ℕ → W → W → ℝ) (k : ℕ) (w w'' : W) :
    chainMat Wd c (k + 2) w w'' = ∑ w' ∈ Wd, c (k + 2) w w' * chainMat Wd c (k + 1) w' w'' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
