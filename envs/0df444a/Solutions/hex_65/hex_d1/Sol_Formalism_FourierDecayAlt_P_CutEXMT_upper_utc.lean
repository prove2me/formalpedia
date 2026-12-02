-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEXMT.upper_utc
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:21:10.871324+00:00
-- url     : https://prove2.me/submissions/330eb55e-0d8b-4a92-99a3-1af6329ce174

import Definitions.hex_7e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
import Definitions.hex_9b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTC
import Mathlib.Tactic
import Theorems.hex_6c.hex_9a.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_upper_utc
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {n : ℕ}
theorem _root_.solution {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ C2.UTset n) : G.upper (StabilizerDisintegration.utc M) = M  := by
  obtain ⟨h1, h2⟩ := hM
  ext i j
  simp only [G.upper, G.strictUpper, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, StabilizerDisintegration.utc]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne]
  · subst h; simp [h2]
  · simp [h.not_gt, h.ne', h1 i j h]

