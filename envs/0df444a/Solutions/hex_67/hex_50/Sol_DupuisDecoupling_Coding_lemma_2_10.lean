-- Prove2me | solution 1 for DupuisDecoupling.Coding.lemma_2_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:23:30.450324+00:00
-- url     : https://prove2.me/submissions/25f04b45-3193-421b-bc76-a3a17e4ee582

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_92.hex_b6.Def_DupuisDecoupling_Coding_OpVec
import Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic

open Matrix

theorem solution {a b : Type} [Fintype b] (ψ : a × b → ℂ) :
    WildeQIT.partialTraceRight (DupuisDecoupling.Coding.ketbra ψ) =
      DupuisDecoupling.Coding.op (ψ ∘ Prod.swap) * (DupuisDecoupling.Coding.op (ψ ∘ Prod.swap))ᴴ := by
  ext i j
  simp [WildeQIT.partialTraceRight, DupuisDecoupling.Coding.ketbra, DupuisDecoupling.Coding.op,
    Matrix.mul_apply, Matrix.vecMulVec_apply]
