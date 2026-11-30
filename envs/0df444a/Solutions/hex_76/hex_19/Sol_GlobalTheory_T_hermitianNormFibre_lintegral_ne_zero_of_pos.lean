-- Prove2me | solution 1 for GlobalTheory.T.hermitianNormFibre_lintegral_ne_zero_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:57:48.325741+00:00
-- url     : https://prove2.me/submissions/13dfb15d-2915-498a-ab2f-5deefdf891af

import Mathlib
import Definitions.hex_a1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreLintegralNeZeroOfPos
import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_dc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreLintegralNeZeroOfPosStatement
import Theorems.hex_d5.hex_6b.Thm_GlobalTheory_FibrePositive_fibre_lintegral_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ActionCoordinates.QuotientMeasure → CDHaar → ∀ (P Q : ℕ) (β : ℝ), (β = 1 ∨ β = -1) → ∀ x₀ : ActionCoordinates.Wsp P Q, ActionCoordinates.qf x₀ = β → ∀ fib : ℝ → Measure (ActionCoordinates.Wsp P Q), ActionCoordinates.IsDxDq β fib → ∀ φ : ActionCoordinates.Wsp P Q → ℝ, Continuous φ → 0 < φ x₀ → ∫⁻ y, ENNReal.ofReal (φ y) ∂(fib β) ≠ 0 := by
  first | exact @GlobalTheory.FibrePositive.fibre_lintegral_ne_zero | exact GlobalTheory.FibrePositive.fibre_lintegral_ne_zero | (intros; apply GlobalTheory.FibrePositive.fibre_lintegral_ne_zero <;> assumption)
end _root_.GlobalTheory.T
