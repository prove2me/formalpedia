-- Prove2me | solution 1 for GlobalTheory.OrbDesc.NSum.eq_uGL_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:32:02.186509+00:00
-- url     : https://prove2.me/submissions/61f59f8a-2532-4e56-8507-5a79ed1556a8

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_df.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZero
import Theorems.hex_7c.hex_15.Thm_GlobalTheory_OrbDesc_NSum_coord_uGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc GlobalTheory.OrbDesc.NSum
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}
namespace GlobalTheory.OrbDesc.NSum
theorem _root_.solution (e : ι ≃ Fin a ⊕ Fin b) {n : GL ι K} (hn : n ∈ blockUni e) :
    n = uGL e (coord e n) := by
  obtain ⟨X, rfl⟩ := hn
  show uGL e (Multiplicative.toAdd X) = uGL e (coord e (uGL e (Multiplicative.toAdd X)))
  rw [coord_uGL]
end GlobalTheory.OrbDesc.NSum
