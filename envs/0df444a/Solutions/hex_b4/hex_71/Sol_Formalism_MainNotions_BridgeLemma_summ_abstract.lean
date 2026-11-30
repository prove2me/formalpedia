-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.summ_abstract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:41:21.458385+00:00
-- url     : https://prove2.me/submissions/8ba444b0-b0ed-4db0-8539-364b119dedbd

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Finset
open scoped ComplexOrder
variable {P ι : Type}
variable {Tau : Type} [Fintype Tau] (HSv : Tau → Type) (ip : ∀ v, HSv v → HSv v → ℂ) (n : P → ℝ) (c c0 : ι → P → ℂ)
  (V : ∀ v, P → HSv v) (cW : ℝ)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution
    (hA1 : ∀ ρ w, c ρ w * ((Real.sqrt (n w) : ℝ) : ℂ) = c0 ρ w * (((Real.sqrt cW)⁻¹ : ℝ) : ℂ)) (ρ : ι)
    (hsum : Summable fun w => ‖c0 ρ w‖ * ∏ v, Real.sqrt (ip v (V v w) (V v w)).re) :
    Summable fun h => ‖c ρ h‖ * Real.sqrt (n h) * ∏ v, Real.sqrt (ip v (V v h) (V v h)).re := by
  refine (hsum.mul_left (Real.sqrt cW)⁻¹).congr fun h => ?_
  have e : ‖c ρ h * ((Real.sqrt (n h) : ℝ) : ℂ)‖ = ‖c0 ρ h * (((Real.sqrt cW)⁻¹ : ℝ) : ℂ)‖ := by
    rw [hA1]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at e
  rw [e]
  ring
end Formalism.MainNotions.BridgeLemma
