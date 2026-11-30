-- Prove2me | solution 1 for GlobalTheory.ZH.FieldOfTest.fractionRing_finite_over_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:51:24.195132+00:00
-- url     : https://prove2.me/submissions/d3b0ba52-dda1-42b2-9ba7-1a9e86da4140

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_bf.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadic
import Theorems.hex_d8.hex_92.Thm_GlobalTheory_ZH_FieldOfTest_isComplete_range_fractionRing
import Theorems.hex_81.hex_e4.Thm_GlobalTheory_ZH_FieldOfTest_exists_finiteDimensional_of_isComplete
import Theorems.hex_97.hex_36.Thm_GlobalTheory_ZH_not_isUnit_OO_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FieldOfTest
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open IntermediateField
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ZH.FieldOfTest
namespace _root_.GlobalTheory.ZH.FieldOfTest
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω]
    [_root_.GlobalTheory.ZH.ArithBase o Ω] (S : _root_.GlobalTheory.ZH.ThetaSys o Ω) (ρ : S.Real)
    (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p)
    (u : ρ.UTest p y₀),
    CharZero u.V ∧ IsLocalHom u.j ∧
      Function.Injective u.j ∧
      ∃ K : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K ∧
        (K : Set (PadicAlgCl p)) =
          Set.range (algebraMap (FractionRing u.V) (PadicAlgCl p)) := by
  intro o Ω _ _ _ _ S ρ p _ y₀ u
  have hinj : Function.Injective u.j := by
    intro x y hxy
    have h := congrArg (fun z : _root_.GlobalTheory.ZH.OO p => (z : PadicAlgCl p)) hxy
    simp only [_root_.GlobalTheory.ZH.ThetaSys.Real.UTest.j] at h
    exact IsFractionRing.injective _ (FractionRing u.V)
      ((algebraMap (FractionRing u.V) (PadicAlgCl p)).injective h)
  refine ⟨?_, ?_, hinj, ?_⟩
  · have : CharZero (_root_.GlobalTheory.ZH.OO p) := inferInstance
    exact (RingHom.charZero_iff hinj).2 this
  · refine ⟨fun x hx => ?_⟩
    set F := FractionRing u.V
    set φ := algebraMap F (PadicAlgCl p)
    set y : F := algebraMap u.V F x
    have hjx : ((u.j x : _root_.GlobalTheory.ZH.OO p) :
        PadicAlgCl p) = φ y := rfl
    have hge : 1 ≤ ‖φ y‖ := by
      have := (_root_.GlobalTheory.ZH.not_isUnit_OO_iff (u.j x)).not.1 (not_not.2 hx)
      rw [hjx] at this
      exact not_lt.1 this
    have hy0 : y ≠ 0 := by
      rintro h0
      rw [h0, map_zero, norm_zero] at hge
      exact absurd hge (by norm_num)
    have hle : ‖φ y⁻¹‖ ≤ 1 := by
      rw [map_inv₀, norm_inv]
      exact inv_le_one_of_one_le₀ hge
    obtain ⟨z, hz⟩ := (u.norm_le y⁻¹).1 hle
    refine IsUnit.of_mul_eq_one z ?_
    apply IsFractionRing.injective u.V F
    rw [map_mul, map_one, hz]
    exact mul_inv_cancel₀ hy0
  · haveI := u.complete
    obtain ⟨K, hK, hKL⟩ := _root_.GlobalTheory.ZH.FieldOfTest.exists_finiteDimensional_of_isComplete p
      (algebraMap (FractionRing u.V) (PadicAlgCl p)).fieldRange
      (by
        rw [RingHom.coe_fieldRange]
        exact _root_.GlobalTheory.ZH.FieldOfTest.isComplete_range_fractionRing _ _ u.norm_le)
    exact ⟨K, hK, by rw [hKL, RingHom.coe_fieldRange]⟩
end _root_.GlobalTheory.ZH.FieldOfTest
end GlobalTheory.ZH.FieldOfTest
