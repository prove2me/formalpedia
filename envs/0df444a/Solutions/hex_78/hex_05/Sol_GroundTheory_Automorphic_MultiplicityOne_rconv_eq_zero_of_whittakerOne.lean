-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.rconv_eq_zero_of_whittakerOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:05:37.768869+00:00
-- url     : https://prove2.me/submissions/9f6dcf5d-46d9-4069-a293-01dcd0b04769

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Theorems.hex_5f.hex_3c.Thm_GroundTheory_Automorphic_MultiplicityOne_lift_coe
import Theorems.hex_ff.hex_f4.Thm_GroundTheory_Automorphic_MultiplicityOne_continuous_lift
import Theorems.hex_21.hex_5a.Thm_GroundTheory_Automorphic_MultiplicityOne_isLeftInvariant_lift
import Theorems.hex_5f.hex_cd.Thm_GroundTheory_Automorphic_MultiplicityOne_isCuspidal_lift
import Theorems.hex_2b.hex_f4.Thm_GroundTheory_Automorphic_MultiplicityOne_lift_mul_finEmb
import Theorems.hex_04.hex_59.Thm_GroundTheory_Automorphic_MultiplicityOne_whittaker_lift
import Theorems.hex_c4.hex_e5.Thm_GroundTheory_Automorphic_MultiplicityOne_IsSmoothTest_exists_finOne_mul
import Theorems.hex_2e.hex_44.Thm_GroundTheory_Automorphic_MultiplicityOne_rconv_mul_finOne
import Theorems.hex_2d.hex_89.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integral_rconv_unip_eq_zero
import Theorems.hex_18.hex_5f.Thm_GroundTheory_Automorphic_MultiplicityOne_eq_zero_of_whittaker_eq_zero
import Theorems.hex_e9.hex_b0.Thm_GroundTheory_Automorphic_RightCosetSpace_continuous_rconv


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
open GroundTheory.Automorphic.MultiplicityOne
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)} (hφ : φ ∈ cuspidalL2 μ)
    {f : CompactlySupportedContinuousMap (normOneGL K n) ℂ} (hf : IsSmoothTest f)
    (h : ∀ x, whittakerOne (rconv Γ₁ μ f φ) x = 0) (x : normOneGL K n) :
    rconv Γ₁ μ f φ x = 0 := by
  obtain ⟨U, hU, hfU⟩ := hf.exists_finOne_mul
  have key := eq_zero_of_whittaker_eq_zero (ϕ := lift (rconv Γ₁ μ f φ))
    (continuous_lift (continuous_rconv Γ₁ μ f φ))
    (isLeftInvariant_lift fun γ hγ y => rconv_mul_left Γ₁ μ f φ hγ y)
    (isCuspidal_lift fun r hr hrn y => integral_rconv_unip_eq_zero μ f hφ hr hrn y)
    ⟨openSubgroupOf U hU, lift_mul_finEmb hU fun u hu y => rconv_mul_finOne μ (hfU u hu) φ y⟩
    (fun g => by rw [whittaker_lift]; exact h _)
  have := congrFun key (x : AdelicGLn.AdelicGL K n)
  rwa [lift_coe] at this
end GroundTheory.Automorphic.MultiplicityOne
