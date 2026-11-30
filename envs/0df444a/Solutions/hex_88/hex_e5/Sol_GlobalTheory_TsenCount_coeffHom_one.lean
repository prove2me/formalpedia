-- Prove2me | solution 1 for GlobalTheory.TsenCount.coeffHom_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:53:04.220809+00:00
-- url     : https://prove2.me/submissions/7520c3d3-88e0-4e66-9271-bb4ee7b982f3

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
import Theorems.hex_bd.hex_db.Thm_GlobalTheory_TsenCount_coeffHom_map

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
theorem _root_.solution : CoeffHom 0 (1 : (MvPolynomial σ k)[X]) := by
  simpa using coeffHom_map (σ := σ) (1 : k[X])
end GlobalTheory.TsenCount
