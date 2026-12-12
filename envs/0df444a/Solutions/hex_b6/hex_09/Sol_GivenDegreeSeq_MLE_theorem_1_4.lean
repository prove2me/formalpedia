-- Prove2me | solution 1 for GivenDegreeSeq.MLE.theorem_1_4
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-12T16:25:46.685978+00:00
-- url     : https://prove2.me/submissions/00acb104-a613-42da-858a-48fe1f862017

import Mathlib
import Definitions.hex_6a.hex_d9.Def_GivenDegreeSeq_MLE_BetaModel
import Theorems.hex_ab.hex_ac.Thm_GivenDegreeSeq_MeanPolytope_theorem_1_4

open GivenDegreeSeq.MLE

theorem solution (n : ℕ) : convexHull ℝ (D n) = closure (R n) := by
  exact GivenDegreeSeq.MeanPolytope.theorem_1_4 n
