-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.continuous_coeffIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:38:46.272142+00:00
-- url     : https://prove2.me/submissions/8d719d0e-e290-4d55-a5be-c7fbb40fdd32

import Mathlib
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Theorems.hex_4b.hex_49.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_coeff
import Theorems.hex_12.hex_d8.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_detPow
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) (θ : levi F n β →* ℝ≥0) (hθ : Continuous θ)
    (w : W) (ℓ : Module.Dual ℂ W) (s : ℂ) : Continuous (coeffIntegrand σ θ w ℓ s) :=
  ((Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp hθ)).mul
    (isLocallyConstant_detPow s).continuous).mul (isLocallyConstant_coeff hσ w ℓ).continuous
end GroundTheory.Automorphic.GodementJacquet
