-- Prove2me | solution 1 for GlobalTheory.TsenCount.coeffHom_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:44:13.917431+00:00
-- url     : https://prove2.me/submissions/54fe6e1f-002e-48e4-b15e-fb22d39f24ab

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed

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
theorem _root_.solution (g : k[X]) :
    CoeffHom 0 (g.map (MvPolynomial.C : k →+* MvPolynomial σ k)) := fun j => by
  rw [coeff_map]
  exact MvPolynomial.isHomogeneous_C _ _
end GlobalTheory.TsenCount
