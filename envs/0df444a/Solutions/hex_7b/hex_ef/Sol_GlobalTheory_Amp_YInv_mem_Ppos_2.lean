-- Prove2me | solution 2 for GlobalTheory.Amp.YInv.mem_Ppos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:34.61593+00:00
-- url     : https://prove2.me/submissions/c5aa3c57-2863-48fe-a35e-8f119cb135ad

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
  exact Iff.rfl
