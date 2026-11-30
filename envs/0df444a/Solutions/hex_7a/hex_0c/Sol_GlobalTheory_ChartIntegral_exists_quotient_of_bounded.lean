-- Prove2me | solution 1 for GlobalTheory.ChartIntegral.exists_quotient_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:18:31.58275+00:00
-- url     : https://prove2.me/submissions/d4bef76e-3e2a-4788-b765-86caf0cc1173

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_62.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsOfCoveringCharts
import Definitions.hex_f2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPointThrough
import Definitions.hex_91.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIsMaximalTensorProductOfIsLocalHom
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsIntegralCoeffZeroMulOfAevalInv
import Definitions.hex_fa.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfIntegralAtAlgebraicPointsSmooth
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_98.hex_28.Thm_GlobalTheory_exists_integral_point_of_complete_case
import Theorems.hex_4e.hex_c2.Thm_GlobalTheory_exists_integral_point_through
import Theorems.hex_57.hex_2c.Thm_GlobalTheory_isIntegral_mul_of_bounded_at_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg GlobalTheory.GoodPts GlobalTheory.GoodTransfer
open GlobalTheory GlobalTheory.ChartIntegral
open GlobalTheory.Reg.NormalCharts GlobalTheory.PlaceCompletion
namespace GlobalTheory.ChartIntegral
theorem _root_.solution (O A : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero O] [CommRing A] [IsDomain A]
    [Algebra O A] [Algebra.FiniteType O A] [IsIntegrallyClosed A]
    (hOA : Function.Injective (algebraMap O A)) (e : A) (he : e ≠ 0) (f : FractionRing A)
    (hf : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra O V]
      [Module.Finite O V] (φ : A →+* V), (∀ a, φ (algebraMap O A a) = algebraMap O V a) → φ e ≠ 0 →
      ∀ a b : A, f * algebraMap A _ b = algebraMap A _ a → φ b ≠ 0 → φ b ∣ φ a) :
    ∃ x s : A, s - 1 ∈ Ideal.map (algebraMap O A) (IsLocalRing.maximalIdeal O) ∧
      f * algebraMap A _ s = algebraMap A _ x := by
  have hid : Function.Injective (algebraMap O O) := fun _ _ h => h
  have : IsLocalHom (algebraMap O O) := ⟨fun _ h => h⟩
  obtain ⟨s, hs, hint⟩ := GlobalTheory.isIntegral_mul_of_bounded_at_points O O hid
    (GlobalTheory.exists_integral_point_of_complete_case
      (fun O B _ _ _ _ _ _ _ _ _ _ M hM hsp e he => GlobalTheory.exists_integral_point_through O B M hM hsp e he)
      O O hid) A (FractionRing A) hOA e he f
    (fun V _ _ _ _ _ φ hφ => hf V φ (fun a => RingHom.congr_fun hφ a))
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  exact ⟨x, s, hs, by rw [hx, _root_.mul_comm]⟩
end GlobalTheory.ChartIntegral
