-- Prove2me | solution 3 for GlobalTheory.Amp.YInv.mem_Ppos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:05:08.702083+00:00
-- url     : https://prove2.me/submissions/b8cd7796-67ce-48a3-9adf-609c4f5fc360

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YInv
variable {k r : ℕ}
theorem solution (z z' : Fin (2 * r + k + 1) → ℂ) (γ x : Mat k r) (p : EuclideanSpace ℂ (Fin (2 * r + k + 1))) :
    p ∈ Ppos k r z z' γ x ↔ (Hpk k r - 1) *ᵥ WithLp.ofLp p = 0 ∧
      x *ᵥ WithLp.ofLp p ∈ Hcom k r z z' γ ⊔ Xsp k r := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop) | grind | aesop
