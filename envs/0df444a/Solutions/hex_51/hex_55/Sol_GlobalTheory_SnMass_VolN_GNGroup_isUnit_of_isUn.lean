-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.GNGroup.isUnit_of_isUn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:23:00.804141+00:00
-- url     : https://prove2.me/submissions/991082c6-8b6f-42f2-b1d1-c235d0b5e2c6

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_76.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentRadicalFormsUnitSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.GNGroup
variable {E : Type} [Field E]
local notation:70 A:70 " ⬝ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
variable [NumberField E]
omit [NumberField E]
namespace GlobalTheory.SnMass.VolN.GNGroup
theorem _root_.solution (σ : E →+* E) {n : ℕ} {J g : Matrix (Fin n) (Fin n) E} (hJ : J.det ≠ 0)
    (h : IsUn σ J g) : IsUnit g := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have := congrArg Matrix.det h
  rw [cT, Matrix.det_mul, Matrix.det_mul] at this
  refine isUnit_iff_ne_zero.2 fun h0 => hJ ?_
  rw [h0, mul_zero] at this
  exact this.symm
end GlobalTheory.SnMass.VolN.GNGroup
