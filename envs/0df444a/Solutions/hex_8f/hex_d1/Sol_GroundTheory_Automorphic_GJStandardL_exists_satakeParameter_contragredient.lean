-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.exists_satakeParameter_contragredient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:21.229937+00:00
-- url     : https://prove2.me/submissions/f1358605-5fd3-45a8-a0dc-0734f63f37e2

import Mathlib
import Definitions.hex_02.hex_87.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
import Theorems.hex_84.hex_cc.Thm_GroundTheory_Automorphic_GodementJacquet_LFunction_eq_prod_of_isSatakeParameter
import Theorems.hex_5c.hex_ea.Thm_GroundTheory_Automorphic_Spherical_exists_satakeParameter
import Theorems.hex_37.hex_12.Thm_GroundTheory_Automorphic_Whittaker_isIrreducible_contragredient
import Theorems.hex_6e.hex_3a.Thm_GroundTheory_Automorphic_isAdmissible_contragredient
import Theorems.hex_45.hex_15.Thm_GroundTheory_Automorphic_isSmooth_contragredient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal Parabolic
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution [NeZero n] (π : Representation ℂ (GL (Fin n) F) V)
    [π.IsIrreducible] (hπ : IsAdmissible π) (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {v₀ : V}
    {ℓ₀ : Module.Dual ℂ V} (hℓ₀K : ℓ₀ ∈ fixedVectors (Representation.dual π) (integralGL F n))
    (hℓ₀ : ℓ₀ v₀ = 1) :
    ∃ z' : Fin n → ℂˣ, Spherical.IsSatakeParameter (contragredient π) μ z' ∧
      ∀ s : ℂ, LFunction (contragredient π) s = ∏ i, (1 - (z' i : ℂ) * qs F s)⁻¹ := by
  have hsm : ℓ₀ ∈ smoothVectors (Representation.dual π) :=
    mem_smoothVectors_of_mem_fixedVectors (isOpen_integralGL F n) hℓ₀K
  have := Whittaker.isIrreducible_contragredient hπ
  have hadm := isAdmissible_contragredient hπ
  have hfix : (⟨ℓ₀, hsm⟩ : smoothVectors (Representation.dual π)) ∈
      fixedVectors (contragredient π) (integralGL F n) :=
    mem_fixedVectors_contragredient.2 (mem_fixedVectors_dual.1 hℓ₀K)
  have hK : fixedVectors (contragredient π) (integralGL F n) ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hfix
    have h0 : ℓ₀ = 0 := congrArg Subtype.val hfix
    rw [h0, LinearMap.zero_apply] at hℓ₀
    exact zero_ne_one hℓ₀
  obtain ⟨z', hz'⟩ := Spherical.exists_satakeParameter (μ := μ) (isSmooth_contragredient π) hK
  exact ⟨z', hz', fun s ↦ LFunction_eq_prod_of_isSatakeParameter hadm hK μ hz' s⟩
end GroundTheory.Automorphic.GJStandardL
