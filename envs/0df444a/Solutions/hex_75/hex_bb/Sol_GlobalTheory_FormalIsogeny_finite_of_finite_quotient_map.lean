-- Prove2me | solution 1 for GlobalTheory.FormalIsogeny.finite_of_finite_quotient_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T00:09:46.795928+00:00
-- url     : https://prove2.me/submissions/5d78d041-7776-4194-b314-05d3dbeff3ce

import Mathlib
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_c6.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_FourierCoeffIntSt
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Theorems.hex_3d.hex_c7.Thm_GlobalTheory_FormalIsogeny_finite_of_finite_quotient_smul_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries
open GlobalTheory GlobalTheory.FormalIsogeny
namespace GlobalTheory.FormalIsogeny
theorem _root_.solution {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) [IsPrecomplete I A] [IsHausdorff (I.map (algebraMap A B)) B]
    [Module.Finite A (B ⧸ I.map (algebraMap A B))] : Module.Finite A B := by
  have : IsHausdorff I B := IsHausdorff.map_algebraMap_iff.1 ‹_›
  have : Module.Finite A (B ⧸ (I • ⊤ : Submodule A B)) := by
    rw [Ideal.smul_top_eq_map]
    exact .equiv (Submodule.Quotient.restrictScalarsEquiv A (I.map (algebraMap A B))).symm
  exact finite_of_finite_quotient_smul_top I
end GlobalTheory.FormalIsogeny
