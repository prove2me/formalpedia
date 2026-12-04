-- Prove2me | solution 1 for GlobalTheory.T.schurComplement_mem_adelicGLSupportedAtFinitePlaces
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:15:25.410554+00:00
-- url     : https://prove2.me/submissions/5bfe5d74-5797-410d-9bde-1b3a8fa01ac2

import Mathlib
import Definitions.hex_bd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurComplementMemAdelicGLSupportedAtFinitePlace
import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_4d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurComplementMemAdelicGLSupportedAtFinitePlaceStatement
import Theorems.hex_af.hex_1f.Thm_GlobalTheory_SchurExt_mkGL_Scof_mem_supS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] (m r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E))) (x : GA E (m + r + 1 + 1)), x ∈ GlobalTheory.JSW.supS E (m + r + 1 + 1) S → IsUnit (Dof (x : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E))).det → mkGL (Scof (x : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E))) ∈ GlobalTheory.JSW.supS E (m + 1) S := by
  first | exact @GlobalTheory.SchurExt.mkGL_Scof_mem_supS | (intros; apply GlobalTheory.SchurExt.mkGL_Scof_mem_supS <;> all_goals assumption)
