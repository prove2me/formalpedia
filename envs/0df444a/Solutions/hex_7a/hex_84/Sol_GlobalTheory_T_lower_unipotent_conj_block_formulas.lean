-- Prove2me | solution 1 for GlobalTheory.T.lower_unipotent_conj_block_formulas
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:02:26.285627+00:00
-- url     : https://prove2.me/submissions/34da224e-3319-4ee5-8913-caf483c095b3

import Mathlib
import Definitions.hex_6e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableHopfOrderSubgroupColength
import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_8e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowerUnipotentConjBlockFormulas
import Theorems.hex_cf.hex_6b.Thm_GlobalTheory_SchurExt_schur_mul_conjLowUni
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
theorem solution : ∀ (R : Type) [CommRing R] (m r : ℕ) (g k : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R), IsUnit (Dof g).det → IsUnit (Dof (conjLowUni (Yof g) k)).det → IsUnit (Dof (g * k)).det ∧ Dof (g * k) = Dof g * Dof (conjLowUni (Yof g) k) ∧ Yof (g * k) = Yof g + Yof (conjLowUni (Yof g) k) ∧ Scof (g * k) = Scof g * Scof (conjLowUni (Yof g) k) ∧ Xof (g * k) = Xof g + Scof g * Xof (conjLowUni (Yof g) k) * (Dof g)⁻¹ := by
  first | exact @GlobalTheory.SchurExt.schur_mul_conjLowUni | (intros; apply GlobalTheory.SchurExt.schur_mul_conjLowUni <;> all_goals assumption)
