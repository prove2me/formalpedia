-- Prove2me | solution 2 for GlobalTheory.HermOpBound.entry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:31.775482+00:00
-- url     : https://prove2.me/submissions/b9849a89-0c44-45e0-b978-fa297b947c4c

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound
theorem solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    star (Pi.single a (1:ℂ) : Fin n → ℂ) ⬝ᵥ M *ᵥ (Pi.single b (1:ℂ)) = M a b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
