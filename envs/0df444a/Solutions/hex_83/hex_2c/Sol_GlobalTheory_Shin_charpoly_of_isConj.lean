-- Prove2me | solution 1 for GlobalTheory.Shin.charpoly_of_isConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:20:36.413136+00:00
-- url     : https://prove2.me/submissions/23f9c152-0f8b-4851-bedd-f8a4e7d9ceeb

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EveryElementIsNorm
import Definitions.hex_30.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftCharpolyRootPowerSumEqNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin
namespace GlobalTheory.Shin
theorem _root_.solution {K : Type} [Field K] {n : ℕ} {a b : GL (Fin n) K} (h : IsConj a b) :
    Matrix.charpoly (a : Matrix (Fin n) (Fin n) K) = Matrix.charpoly (b : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
end GlobalTheory.Shin
