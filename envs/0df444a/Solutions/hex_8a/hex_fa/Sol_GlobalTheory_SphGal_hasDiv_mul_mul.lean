-- Prove2me | solution 1 for GlobalTheory.SphGal.hasDiv_mul_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:05:53.832125+00:00
-- url     : https://prove2.me/submissions/72f69faa-004a-40d3-8ab3-69f15cd2dc30

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_a0.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZpowMemOfValOne
import Definitions.hex_16.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorIndicatorMemHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.SphGal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
theorem solution {O : Subring L} {d : List ℤ} {g : GL (Fin n) L} (h : HasDiv O d g) {a b : GL (Fin n) L}
    (ha : a ∈ GLint (Fin n) O) (hb : b ∈ GLint (Fin n) O) : HasDiv O d (a * g * b) := by
  obtain ⟨ϖ, hϖ, a', ha', b', hb', e⟩ := h
  refine ⟨ϖ, hϖ, a * a', mul_mem ha ha', b' * b, mul_mem hb' hb, ?_⟩
  simp only [Units.val_mul, e, Matrix.mul_assoc]
