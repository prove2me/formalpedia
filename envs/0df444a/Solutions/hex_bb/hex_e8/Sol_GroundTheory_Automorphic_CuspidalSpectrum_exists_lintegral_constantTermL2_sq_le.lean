-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_lintegral_constantTermL2_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:02:15.888216+00:00
-- url     : https://prove2.me/submissions/fea0c745-6bf5-4350-993f-8c5644974d7a

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => rationalGLOne K n
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (r : ℕ) {S : Set (normOneGL K n)} (hS : IsCompact S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : Lp ℂ 2 (quotientMeasure Γ₁ μ),
      (∫⁻ y in S, ‖constantTermL2 μ r φ y‖ₑ ∂μ) ^ 2 ≤ C * ‖φ‖ₑ ^ 2 := by
  obtain ⟨C, hC, hCφ⟩ := exists_lintegral_unip_sq_le μ r hS
  refine ⟨C, hC, fun φ => le_trans ?_ (hCφ φ)⟩
  gcongr with y
  exact enorm_integral_le_lintegral_enorm _
end GroundTheory.Automorphic.CuspidalSpectrum
