-- Prove2me | solution 2 for GlobalTheory.T.exists_deltaRingStructure_quotient_span
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T00:38:35.806482+00:00
-- url     : https://prove2.me/submissions/364d8d84-5374-4e62-8d4d-0fe6b7a21063

import Mathlib
import Definitions.hex_48.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeltaRingStructureQuotientSpan
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_80.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeltaRingStructureQuotientSpanStatement
import Theorems.hex_a6.hex_81.Thm_GlobalTheory_BSP_delta_quot_span
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (D : Delta l A) (s : Set A), (∀ x ∈ s, D.δ x ∈ Ideal.span s) → ∃ D' : Delta l (A ⧸ Ideal.span s), IsδMap D D' (Ideal.Quotient.mk (Ideal.span s)) := by
  first
  | exact GlobalTheory.BSP.delta_quot_span
  | (intros; exact GlobalTheory.BSP.delta_quot_span)
  | (apply GlobalTheory.BSP.delta_quot_span <;> first | assumption | infer_instance)
