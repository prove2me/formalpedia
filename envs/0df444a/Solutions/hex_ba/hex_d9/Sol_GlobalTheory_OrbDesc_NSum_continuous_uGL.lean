-- Prove2me | solution 1 for GlobalTheory.OrbDesc.NSum.continuous_uGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:27:56.16624+00:00
-- url     : https://prove2.me/submissions/ced9ef07-9959-49ee-bf10-75b75946fd90

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_df.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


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
variable [TopologicalSpace K] [IsTopologicalRing K]
namespace GlobalTheory.OrbDesc.NSum
theorem _root_.solution (e : ι ≃ Fin a ⊕ Fin b) : Continuous (uGL e : (Fin a → Fin b → K) → GL ι K) := by
  have hu : Continuous (uMat e : (Fin a → Fin b → K) → Matrix ι ι K) := by
    unfold uMat
    exact (Continuous.matrix_fromBlocks continuous_const continuous_id continuous_const
      continuous_const).matrix_reindex _ _
  exact Units.continuous_iff.2 ⟨hu, hu.comp continuous_neg⟩
end GlobalTheory.OrbDesc.NSum
