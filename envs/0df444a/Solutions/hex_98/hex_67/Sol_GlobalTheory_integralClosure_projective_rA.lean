-- Prove2me | solution 1 for GlobalTheory.integralClosure_projective_rA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:01:34.888927+00:00
-- url     : https://prove2.me/submissions/190ed65e-4bf9-41af-82cb-8a95799df5ff

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_4b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoverChartSmoothNormal
import Definitions.hex_e1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquivStatement
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_b1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureProjectiveOverStandardOpenRing
import Theorems.hex_07.hex_11.Thm_GlobalTheory_T_finite_cover_chart_smooth_normal
import Theorems.hex_f1.hex_96.Thm_GlobalTheory_T_standardAffineOpen_ring_polynomialEquiv
import Theorems.hex_d0.hex_9a.Thm_GlobalTheory_flat_of_isRegularRing_of_isRegularRing
import Theorems.hex_30.hex_a8.Thm_GlobalTheory_isRegularRing_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory
theorem _root_.solution : ∀ (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F),
    IsFinCover k K x → ∀ i, Module.Projective (rA k x {i}) (integralClosure (rA k x {i}) K) := by
  intro k _ _ F K _ _ _ _ _ _ d x h i
  obtain ⟨hfin, -, hsm⟩ := GlobalTheory.T.finite_cover_chart_smooth_normal k F K d x h {i} (Finset.singleton_nonempty i)
  obtain ⟨e, -⟩ := GlobalTheory.T.standardAffineOpen_ring_polynomialEquiv k F d x h.pd i
  haveI : IsRegularRing (rA k x {i}) := IsRegularRing.of_ringEquiv e.toRingEquiv
  haveI : IsNoetherianRing (rA k x {i}) := inferInstance
  haveI : IsDomain (rA k x {i}) := inferInstance
  haveI : IsIntegrallyClosed (rA k x {i}) :=
    haveI : UniqueFactorizationMonoid (MvPolynomial (Fin d) k) := inferInstance
    haveI : UniqueFactorizationMonoid (rA k x {i}) :=
      (MulEquiv.uniqueFactorizationMonoid e.toMulEquiv inferInstance)
    inferInstance
  haveI : IsRegularRing (rB k K x {i}) := GlobalTheory.isRegularRing_of_smooth k _
  haveI hB : IsRegularRing (integralClosure (rA k x {i}) K) := ‹IsRegularRing (rB k K x {i})›
  haveI : IsNoetherianRing (integralClosure (rA k x {i}) K) := inferInstance
  haveI : IsDomain (integralClosure (rA k x {i}) K) := inferInstance
  haveI : Algebra.IsIntegral (rA k x {i}) (integralClosure (rA k x {i}) K) := inferInstance
  haveI : FaithfulSMul (rA k x {i}) (integralClosure (rA k x {i}) K) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b hab
    have := congrArg (fun y : integralClosure (rA k x {i}) K => (y : K)) hab
    exact Subtype.ext ((algebraMap F K).injective this)
  haveI : Algebra.HasGoingDown (rA k x {i}) (integralClosure (rA k x {i}) K) := inferInstance
  haveI : Module.Flat (rA k x {i}) (integralClosure (rA k x {i}) K) := by
    refine GlobalTheory.flat_of_isRegularRing_of_isRegularRing fun q hq => ?_
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (q.under (rA k x {i})) q]
    · exact le_self_add
    all_goals first | assumption | infer_instance
  haveI : Module.FinitePresentation (rA k x {i}) (integralClosure (rA k x {i}) K) :=
    Module.finitePresentation_of_finite _ _
  exact Module.Flat.projective_of_finitePresentation
end GlobalTheory
