-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CTFin.CapFactor.two_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:40:12.230687+00:00
-- url     : https://prove2.me/submissions/d4f7ae4d-1c49-4637-a21b-d8cd186ffc4b

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin GlobalTheory.SmGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapFactor
theorem solution (n : Fin 2 → ℕ) : ∑ i, n i = n 0 + n 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
