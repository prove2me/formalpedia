-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.VacD.dR_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:53:39.08967+00:00
-- url     : https://prove2.me/submissions/b69a9636-a6d9-4ac1-ac23-3e3c5fb8358d

import Definitions.hex_bd.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GramXDiag
import Definitions.hex_7a.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DRConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacD
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacB
variable {n : ℕ}
theorem solution (β β' : Fin n → ℝ) : dR β + dR β' = dR (fun j => β j + β' j) := by
  ext i j
  by_cases h : i = j <;> simp [dR, Matrix.diagonal_apply, h]
