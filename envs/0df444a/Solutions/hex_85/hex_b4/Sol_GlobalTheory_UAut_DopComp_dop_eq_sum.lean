-- Prove2me | solution 1 for GlobalTheory.UAut.DopComp.dop_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:18:10.320278+00:00
-- url     : https://prove2.me/submissions/3b266e61-7cc9-46b4-9fff-b8f42b158488

import Mathlib
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_ae.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DopEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.DopComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution (z : List (ℝ → GAd σ J) →₀ ℂ) (f : GAd σ J → ℂ) :
    dop z f = ∑ l ∈ z.support, z l • l.foldr lineDer f := by
  funext g
  simp only [dop, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
