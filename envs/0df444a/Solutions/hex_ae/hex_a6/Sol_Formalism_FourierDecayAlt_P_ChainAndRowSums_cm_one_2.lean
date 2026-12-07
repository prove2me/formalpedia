-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.ChainAndRowSums.cm_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:46:52.619047+00:00
-- url     : https://prove2.me/submissions/d83fdaad-9692-42c4-9b04-2d9a6ee7b2e6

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
theorem solution {W : Type} (Wd : Finset W) (c : ℕ → W → W → ℝ) : chainMat Wd c 1 = c 1 := by 
  first | rfl | exact map_one _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
