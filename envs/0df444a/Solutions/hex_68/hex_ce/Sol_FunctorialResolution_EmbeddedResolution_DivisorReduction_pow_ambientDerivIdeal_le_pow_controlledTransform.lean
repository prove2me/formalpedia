-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.DivisorReduction.pow_ambientDerivIdeal_le_pow_controlledTransform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:20:07.723569+00:00
-- url     : https://prove2.me/submissions/34f11f04-9a01-4e7c-8b3b-86aa3e4baaf7

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_be.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_PowerContainmentAndOrderLocus
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_a3.hex_f6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ControlledTransformBasic
import Definitions.hex_38.hex_d9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_AmbientEmbedding
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_44.hex_ca.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ControlledTransformPowers
import Theorems.hex_98.hex_48.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_pow
import Theorems.hex_d1.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_controlledTransform_zero
import Theorems.hex_f9.hex_0c.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_pow_controlledTransform_le_pow_controlledTransform_succ
import Theorems.hex_21.hex_68.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_ambientBlowupSeq_length
import Theorems.hex_8e.hex_40.Thm_FunctorialResolution_EmbeddedResolution_IsDerivBalanced_derivIdealSheafIterate_pow_le
import Theorems.hex_9f.hex_de.Thm_FunctorialResolution_EmbeddedResolution_isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.controlledTransform_zero


section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace BlowupSequenceData
private theorem pow_controlledTransform_le_pow_controlledTransform_of_dvd {X : Scheme.{u}} (d : BlowupSequenceData X)
    (K A : X.IdealSheafData) (m l : ℕ) (hbase : K ^ m ≤ A ^ (m - l)) (t : ℕ)
    (ht : t ≤ d.length)
    (hdivA : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      Blowup.exceptionalIdeal (d.map i) (d.center i) ^ m * B = (d.controlledTransform A m i).comap (d.map i))
    (hdivK : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      Blowup.exceptionalIdeal (d.map i) (d.center i) ^ (m - l) * B =
        (d.controlledTransform K (m - l) i).comap (d.map i)) :
    d.controlledTransform K (m - l) t ^ m ≤ d.controlledTransform A m t ^ (m - l) := by
  revert ht hdivA hdivK
  induction t with
  | zero =>
      intro _ _ _
      rw [BlowupSequenceData.controlledTransform_zero, BlowupSequenceData.controlledTransform_zero,
        ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_pow]
      exact Scheme.IdealSheafData.comap_mono (f := d.isoZero.hom) hbase
  | succ n ih =>
      intro ht hdivA hdivK
      have hn : n < d.length := lt_of_lt_of_le (Nat.lt_succ_self n) ht
      have hcart : Blowup.IsLocallyGeneratedByNonZeroDivisor (Blowup.exceptionalIdeal (d.map n) (d.center n)) :=
        isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal (d.isBlowup n hn)
      exact pow_controlledTransform_le_pow_controlledTransform_succ d K A m l n hcart
        (hdivK n (Nat.lt_succ_self n)) (hdivA n (Nat.lt_succ_self n))
        (ih (le_of_lt hn) (fun i hi => hdivA i (Nat.lt_succ_of_lt hi))
          (fun i hi => hdivK i (Nat.lt_succ_of_lt hi)))
end BlowupSequenceData
namespace DivisorReduction
end DivisorReduction
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.DivisorReduction
namespace FunctorialResolution.EmbeddedResolution.DivisorReduction
theorem _root_.solution
    (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (hno : BlowupPreservesNoetherian.{u})
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (restrictToBoundaryDivisor T j hj I₀ E₀).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hbal : IsDerivBalanced T.base T.structMap I₀ T.mult)
    (l : ℕ) (hl : l < T.mult) (t : ℕ) (ht : t ≤ s.length)
    (hdivA : ∀ i < t, ∃ B : ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      Blowup.exceptionalIdeal ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map i)
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).controlledTransform I₀ T.mult i).comap
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map i))
    (hdivD : ∀ i < t, ∃ B : ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      Blowup.exceptionalIdeal ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map i)
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr l i).comap
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map i)) :
    ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
      (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).controlledTransform I₀ T.mult t ^ (T.mult - l) := by
  have ht' : t ≤ (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).length := by
    rw [ambientBlowupSeq_length hres hno T j hj I₀ E₀ s hpr]
    exact ht
  exact BlowupSequenceData.pow_controlledTransform_le_pow_controlledTransform_of_dvd (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr)
    (derivIdealSheafIterate T.base T.structMap l I₀) I₀ T.mult l
    (IsDerivBalanced.derivIdealSheafIterate_pow_le T.base T.structMap hbal hl) t ht' hdivA hdivD
end FunctorialResolution.EmbeddedResolution.DivisorReduction
