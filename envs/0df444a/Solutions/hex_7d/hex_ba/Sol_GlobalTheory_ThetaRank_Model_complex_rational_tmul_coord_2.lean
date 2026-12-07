-- Prove2me | solution 2 for GlobalTheory.ThetaRank.Model.complex_rational_tmul_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:32:51.398212+00:00
-- url     : https://prove2.me/submissions/34ac183a-d065-4e81-bfe5-dda44ba317fd

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open GlobalTheory.ThetaRank.Model
theorem solution (z : ℂ) (w : Fin 2 → ℚ) (a : Fin 2) : c2 (z ⊗ₜ[ℤ] w) a = z * w a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
