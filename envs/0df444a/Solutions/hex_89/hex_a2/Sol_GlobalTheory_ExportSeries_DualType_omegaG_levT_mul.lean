-- Prove2me | solution 1 for GlobalTheory.ExportSeries.DualType.omegaG_levT_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:58:43.512436+00:00
-- url     : https://prove2.me/submissions/f23ea37c-6317-4072-b641-be34da593118

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_c7.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReductions
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksPropertiesStatement
import Definitions.hex_e0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTwistFamilySpecializationGoodStatement
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacC
import Definitions.hex_45.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypeResidueCharsUnramifiedTupleStatement
import Definitions.hex_67.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionTrivialOffSupport
import Definitions.hex_99.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryDetCharacterEqProdResidueGoodBaseFrameStatement
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Theorems.hex_d0.hex_9a.Thm_GlobalTheory_ExportSeries_DualType_omegaG_levT_of
import Theorems.hex_41.hex_ef.Thm_GlobalTheory_ExportSeries_DualType_omegaG_levT_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_AdjDatumMove_lowZero_mul_iff
import Theorems.hex_72.hex_65.Thm_GlobalTheory_AdjDatumMove_topL_mul
import Theorems.hex_8e.hex_21.Thm_GlobalTheory_ExportSeries_topL_mul
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_56.hex_70.Thm_GlobalTheory_ParabolicDatum_topL_mul
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_5f.Thm_GlobalTheory_StepLaw_TypeDatum_topL_mul
import Theorems.hex_c5.hex_44.Thm_GlobalTheory_TwistDetStab_val_mul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepLaw (ResAt UnrOff)
variable {D : D7} {S T : HSp D}
variable {n r : ℕ}
open Classical
namespace GlobalTheory.ExportSeries.DualType
theorem _root_.solution (G : TypeDat D r) (hr : r ≤ n) (K : ∀ PP : Pl D.host.E, GL (Fin n) (kP PP))
    (hK : ∀ PP ∈ G.Pg, K PP ∈ blockTri (blk2 r)) (a : G0 G.Pg r) (ha : ∀ PP : ↥G.Pg, a PP = upperLeftBlock hr (K PP.1)) (hH : a ∈ G.P.H)
    (y : ∀ PP : Pl D.host.E, Matrix (Fin n) (Fin r) (kP PP)) :
    omegaG G.levT G.muC (fun PP => (K PP).val * y PP) = (((G.P.chi ⟨a, hH⟩ : ℂˣ) : ℂ) *
      ∏ PP : ↥G.Pg, (((G.muC PP.1 (GeneralLinearGroup.det (a PP)) : ℂˣ)) : ℂ)⁻¹) * omegaG G.levT G.muC y := by
  have eK : ∀ PP (u : Matrix (Fin n) (Fin r) (kP PP)), (K PP).val * u = (K PP).val * u * ((1 : GL (Fin r) (kP PP))).val := fun PP u => by
    rw [Units.val_one, Matrix.mul_one]
  have low : ∀ PP ∈ G.Pg, ∀ u : Matrix (Fin n) (Fin r) (kP PP), LowZero r ((K PP).val * u) ↔ LowZero r u := fun PP hP u => by
    rw [eK]; exact GlobalTheory.AdjDatumMove.lowZero_mul_iff (hK PP hP) 1 u
  have top : ∀ PP : ↥G.Pg, LowZero r (y PP.1) → topL r ((K PP.1).val * y PP.1) = (a PP).val * topL r (y PP.1) := fun PP hu => by
    have := GlobalTheory.AdjDatumMove.topL_mul hr (hK PP.1 PP.2) 1 hu
    rw [Matrix.mul_one, Matrix.mul_one] at this
    rw [this, ha]
  by_cases hy : (∀ PP ∈ G.Pg, LowZero r (y PP)) ∧ ∃ g : G0 G.Pg r, (∀ PP : ↥G.Pg, (g PP).val = topL r (y PP.1)) ∧ g ∈ G.P.H
  · obtain ⟨h0, g, hg, hgH⟩ := hy
    rw [omegaG_levT_of G h0 g hg hgH,
      omegaG_levT_of G (fun PP hP => (low PP hP _).2 (h0 PP hP)) (a * g)
        (fun PP => by rw [top PP (h0 PP.1 PP.2), ← hg PP]; rfl) (mul_mem hH hgH)]
    have e : (⟨a * g, mul_mem hH hgH⟩ : G.P.H) = ⟨a, hH⟩ * ⟨g, hgH⟩ := rfl
    rw [e, map_mul, Units.val_mul]
    have e2 : ∀ PP : ↥G.Pg, (((G.muC PP.1 (GeneralLinearGroup.det ((a * g) PP)) : ℂˣ)) : ℂ)⁻¹ =
        (((G.muC PP.1 (GeneralLinearGroup.det (a PP)) : ℂˣ)) : ℂ)⁻¹ * (((G.muC PP.1 (GeneralLinearGroup.det (g PP)) : ℂˣ)) : ℂ)⁻¹ := fun PP => by
      rw [Pi.mul_apply, map_mul, map_mul, Units.val_mul, mul_inv]
    rw [Finset.prod_congr rfl fun PP _ => e2 PP, Finset.prod_mul_distrib]
    ring
  · rw [omegaG_levT_zero G hy, mul_zero]
    refine omegaG_levT_zero G fun h => hy ?_
    obtain ⟨h0, g, hg, hgH⟩ := h
    have h0' : ∀ PP ∈ G.Pg, LowZero r (y PP) := fun PP hP => (low PP hP _).1 (h0 PP hP)
    refine ⟨h0', a⁻¹ * g, fun PP => ?_, mul_mem (inv_mem hH) hgH⟩
    have := (hg PP).trans (top PP (h0' PP.1 PP.2))
    show ((a PP)⁻¹ * g PP).val = _
    rw [Units.val_mul, this, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
end GlobalTheory.ExportSeries.DualType
