-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.continuous_leviIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:49:04.774696+00:00
-- url     : https://prove2.me/submissions/a22dc8b3-e5a5-46d7-805d-6228fbd3b112

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Theorems.hex_e0.hex_cc.Thm_GroundTheory_Automorphic_GodementJacquet_leviIntegrand_eq
import Theorems.hex_02.hex_51.Thm_GroundTheory_Automorphic_GodementJacquet_IsLeviSchwartz_isLocallyConstant
import Theorems.hex_a4.hex_72.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_coeffIntegrand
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
open Matrix GLnLocal Parabolic MeasureTheory Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) (θ : levi F n β →* ℝ≥0) (hθ : Continuous θ)
    {Ψ : Matrix (Fin n) (Fin n) F → ℂ} (hΨ : IsLeviSchwartz β Ψ) (w : W) (ℓ : Module.Dual ℂ W)
    (s : ℂ) : Continuous (leviIntegrand σ θ Ψ w ℓ s) := by
  have : leviIntegrand σ θ Ψ w ℓ s = fun m : levi F n β =>
      Ψ ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * coeffIntegrand σ θ w ℓ s m :=
    funext fun m => leviIntegrand_eq θ Ψ w ℓ s m
  rw [this]
  exact hΨ.isLocallyConstant.continuous.mul (continuous_coeffIntegrand hσ θ hθ w ℓ s)
end GroundTheory.Automorphic.GodementJacquet
