-- Prove2me | solution 1 for GlobalTheory.IntTerm.up_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:38:39.66183+00:00
-- url     : https://prove2.me/submissions/c96964f2-2897-4e5e-8a80-0c9ff8ac1e75

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Theorems.hex_0b.hex_0b.Thm_GlobalTheory_IntTerm_up_det
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable {m : ℕ} {u v : Matrix (Fin m) (Fin m) E}
theorem solution (hu : IsUp u) : u⁻¹ * u = 1 := by
  exact Matrix.nonsing_inv_mul _ (by simp [up_det hu])
