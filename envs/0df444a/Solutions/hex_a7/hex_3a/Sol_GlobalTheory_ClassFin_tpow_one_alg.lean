-- Prove2me | solution 1 for GlobalTheory.ClassFin.tpow_one_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:29.212753+00:00
-- url     : https://prove2.me/submissions/de4983ff-389e-451d-a399-bc5b1b952edd

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
import Theorems.hex_d4.hex_84.Thm_GlobalTheory_ClassFin_tpow_diagonal_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R]
omit [Fintype ι]
namespace GlobalTheory.ClassFin
theorem _root_.solution (n : ℕ) : tpow n (1 : Matrix ι ι R) = 1 := by
  have h := tpow_diagonal_alg (ι := ι) n (fun _ => (1 : R))
  simpa using h
end GlobalTheory.ClassFin
