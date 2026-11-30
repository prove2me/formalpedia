-- Prove2me | solution 1 for GlobalTheory.TsenCount.CoeffHom.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:11:34.65591+00:00
-- url     : https://prove2.me/submissions/d3971c5d-061f-4a81-9669-e2f26a1e077f

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
import Theorems.hex_1f.hex_9f.Thm_GlobalTheory_TsenCount_CoeffHom_mul
import Theorems.hex_88.hex_e5.Thm_GlobalTheory_TsenCount_coeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.TsenCount
open Polynomial
variable {σ k : Type} [CommRing k]
namespace GlobalTheory.TsenCount
namespace CoeffHom
theorem _root_.solution {p : (MvPolynomial σ k)[X]} (hp : CoeffHom 1 p) (m : ℕ) :
    CoeffHom m (p ^ m) := by
  induction m with
  | zero => simpa using coeffHom_one
  | succ m ih => rw [pow_succ]; exact ih.mul hp
end CoeffHom
end GlobalTheory.TsenCount
