-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.Expand.entry_same
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:05.073455+00:00
-- url     : https://prove2.me/submissions/c72862cf-ffa1-4f9f-9f61-f5e63085943c

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_55.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebra
import Definitions.hex_d4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignatureLieSetExpandOrthonormalBases
import Theorems.hex_21.hex_a7.Thm_GlobalTheory_TypeSum_CasBasis_mem_lieSet_iff_entry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.Expand
variable {n : ℕ}
variable {ε : Fin n → Bool}
theorem solution {U : Mx n} (hU : U ∈ lieSet ε) {a b : Fin n} (h : ε a = ε b) : U b a = -star (U a b) := by
  have h1 := (mem_lieSet_iff_entry.mp hU) a b
  rw [h] at h1
  have : (starRingEnd ℂ) (U b a) = -U a b := by
    rcases hb : ε b <;> simp [hb] at h1 <;> first | linear_combination h1 | linear_combination -h1
  have h3 := congrArg (starRingEnd ℂ) this
  simp at h3
  simpa [Complex.star_def] using h3
