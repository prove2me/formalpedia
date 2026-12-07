-- Prove2me | solution 2 for GlobalTheory.CellDec.adl_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:53:36.674161+00:00
-- url     : https://prove2.me/submissions/7bfce3c5-5c00-450b-b733-ffe8feb114a4

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaCellDecomposition
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_25.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyDefiniteUnitaryLocalPointMemMaxCompact
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CellDec
open Filter
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem solution (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ) : adl ϖ 0 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
