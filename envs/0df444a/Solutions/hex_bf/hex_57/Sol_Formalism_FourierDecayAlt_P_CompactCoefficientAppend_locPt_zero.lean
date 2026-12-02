-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CompactCoefficientAppend.locPt_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:42:36.811928+00:00
-- url     : https://prove2.me/submissions/26335243-0034-4b52-bf5f-a0edbf5d274d

import Definitions.hex_db.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCoefContSupp
import Definitions.hex_cb.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopUnipotentIntegralRankZero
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
noncomputable section
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CompactCoefficientAppend
theorem _root_.solution {h : C.LPt} {n : ℕ} (hh : D.IsLocPt h n) (hn : n = 0) : h = []  := by
  obtain ⟨h1, h2⟩ := hh
  subst hn
  cases h with
  | nil => rfl
  | cons b t =>
    exfalso
    have := h1 b (by simp)
    simp [D.ptSize] at h2
    omega

