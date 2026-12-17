-- Prove2me | solution 1 for GlobalTheory.T.filtration_degree_recursion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:37.283556+00:00
-- url     : https://prove2.me/submissions/c06ca836-ab05-4f7b-a177-a5a5856eaf3a

import Mathlib
import Definitions.hex_e3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationDegreeRecursion
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_dd.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationDegreeRecursionStatement
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_1c.hex_0e.Thm_GlobalTheory_LieRead_deg_stepLat_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.LieRead
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Setup D) (K : Type) [Field K] [NumberField K] (F : SemiFib K) (h : HermFam K (Fin F.P₀.g → K)), F.P₀.g = (letters O.S.Dw).length → Full F.lieLat → ∀ (τ : D.host.E →+* ℂ) (i : ℕ), i < O.S.Dw.mult τ → deg h (stepLat O F τ (i + 1)) = deg h (stepLat O F τ i) + stepGrDeg O F h τ i := by
  first | exact @GlobalTheory.LieRead.deg_stepLat_succ | exact GlobalTheory.LieRead.deg_stepLat_succ | (intros; apply GlobalTheory.LieRead.deg_stepLat_succ <;> assumption)
end _root_.GlobalTheory.T
