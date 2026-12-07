-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DiracK.delta4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:44.713476+00:00
-- url     : https://prove2.me/submissions/de8f9d94-234f-4b21-a150-47486520b29d

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]
theorem solution (H : Fin n → Fin n → A) (a b : Fin n) :
    ∑ c, ∑ d, H c d * (if c = b then (if d = a then (2 : ℂ) • (1 : A) else 0) else 0) = (2 : ℂ) • H b a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
