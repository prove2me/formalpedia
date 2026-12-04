-- Prove2me | solution 1 for GlobalTheory.FunObj.deltaForm_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:18:17.896399+00:00
-- url     : https://prove2.me/submissions/5d8dee2b-99d2-4997-8565-40351bd0c705

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_11.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_IsCyclotomicExtensionFourSlopeModelField
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG
open GlobalTheory.ChiGrid GlobalTheory.TestLat
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {Γ A K M : Type} [Group Γ] [Group A] [Field K] [AddCommGroup M] [Module K M]
  (ι : Γ →* A) (U : Subgroup A) (ρ : Γ →* Module.End K M)
namespace GlobalTheory.FunObj
theorem _root_.solution (x : A) (v : M) (g : A) {u : A} (hu : u ∈ U) :
    deltaForm ι U ρ x v (g * u) = deltaForm ι U ρ x v g := by
  unfold deltaForm
  refine finsum_congr fun γ => ?_
  have : x⁻¹ * ((ι γ)⁻¹ * (g * u)) ∈ U ↔ x⁻¹ * ((ι γ)⁻¹ * g) ∈ U := by
    rw [← mul_assoc _ g, ← mul_assoc x⁻¹, U.mul_mem_cancel_right hu]
  exact propext this ▸ rfl
end GlobalTheory.FunObj
