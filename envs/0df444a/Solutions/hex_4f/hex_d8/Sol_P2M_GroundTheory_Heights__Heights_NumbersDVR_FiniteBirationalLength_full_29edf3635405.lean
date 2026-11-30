-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_FiniteBirationalLength_full_29edf3635405
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:27:30.760366+00:00
-- url     : https://prove2.me/submissions/6a69f63e-9442-4131-a16d-3ebc6f98a84a

import Mathlib
import Definitions.hex_09.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreDegreeCut
import Definitions.hex_d8.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PFiniteAlgebraLengthSum
import Definitions.hex_c1.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PLengthDecomp
import Definitions.hex_b6.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KrullDimQuotientEqOneIffEqBot
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Theorems.hex_e0.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiniteBirationalLength_length_quot_maximal_eq_inertiaDeg_25d10f246ff4
import Theorems.hex_54.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_FiniteAlgebraLengthSum_proof_0bd46f3576aa
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_57.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_finite_maximalSpectrum_0d05a3129625
import Theorems.hex_f8.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_proof_ad84518a0f0a
import Theorems.hex_5c.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_AI_dimOneTorsionFreeFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open Module IsLocalRing
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.FiniteBirationalLength
namespace GroundTheory.Heights₂.Heights.NumbersDVR.FiniteBirationalLength
theorem _root_.solution : FiniteBirationalLength.Statement.{u} := by
  intro A B _ _ _ _ _ _ _ _ hdim hinj hrank z hz
  classical
  have hfinMS := Vertical.LengthDecomp.finite_maximalSpectrum (R := A) (B := B)
  have hfin : Finite {𝔫 : Ideal B // 𝔫.IsMaximal} :=
    Finite.of_injective
      (fun 𝔫 : {𝔫 : Ideal B // 𝔫.IsMaximal} => (⟨𝔫.1, 𝔫.2⟩ : MaximalSpectrum B))
      (fun a b h => Subtype.ext (congrArg MaximalSpectrum.asIdeal h))
  refine ⟨hfin, ?_⟩
  let : Fintype {𝔫 : Ideal B // 𝔫.IsMaximal} := Fintype.ofFinite _
  have : Module.IsTorsionFree A B := isTorsionFree_iff_algebraMap_injective.mpr hinj
  have h1 := ReciprocityTheory.ChartRestriction.G.AI.dimOneTorsionFreeFormula A B z hdim hz
  rw [hrank, Nat.cast_one, one_mul, Ring.ord] at h1
  let hP : ∀ 𝔫 : {𝔫 : Ideal B // 𝔫.IsMaximal}, 𝔫.1.IsPrime := fun 𝔫 => 𝔫.2.isPrime
  have h2 := FieldNumbers.FiniteAlgebraLengthSum.proof A B {𝔫 : Ideal B // 𝔫.IsMaximal}
    (fun 𝔫 => 𝔫.1) (fun 𝔫 => 𝔫.2) Subtype.val_injective (fun M hM => ⟨⟨M, hM⟩, rfl⟩)
    (fun 𝔫 => Localization.AtPrime 𝔫.1) (fun 𝔫 => inferInstance) z
  rw [← h1, h2, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun 𝔫 _ => ?_
  have := 𝔫.2
  rw [length_quot_maximal_eq_inertiaDeg, Ring.ord]
end GroundTheory.Heights₂.Heights.NumbersDVR.FiniteBirationalLength
