-- Prove2me | solution 1 for GlobalTheory.ExportSeries.isInt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:41:14.175176+00:00
-- url     : https://prove2.me/submissions/4b43acf6-aa57-4624-aaad-6e3059680eb5

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_36.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictHalfApply
import Definitions.hex_68.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceModelCompRestrictToHalfLatticeIndicatorStatement
import Definitions.hex_62.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdeleCMMemIntegralOfIdempotentStatement
import Definitions.hex_60.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatricesIntegralOfMemCompletedLatticeStatement
import Definitions.hex_f0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletedLatticeOfFrameMatrixIntegralStatement
import Definitions.hex_4a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatrixReductionEqOfHalfIdempotentSubsetStatement
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlaces
import Theorems.hex_49.hex_aa.Thm_GlobalTheory_ExportSeries_isIntM_of_mem_lat_half
import Theorems.hex_ca.hex_eb.Thm_GlobalTheory_ExportSeries_mem_lat_of_isIntM_half
import Theorems.hex_27.hex_ad.Thm_GlobalTheory_ExportSeries_halfIdem_eq_add
import Theorems.hex_cd.hex_49.Thm_GlobalTheory_ExportSeries_PlacesOK_empty_sdiff
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ExportSeries_idem_mul_self_of
import Theorems.hex_88.hex_5e.Thm_P2M_GlobalTheory_ExportSeries_frMapO_add__b1d43ca04c98
import Theorems.hex_5f.hex_97.Thm_GlobalTheory_ExportSeries_frMapO_smul
import Theorems.hex_6b.hex_b8.Thm_GlobalTheory_ExportSeries_frMapAdj_smul
import Theorems.hex_1e.hex_d6.Thm_GlobalTheory_ExportSeries_isIntM_smul
import Theorems.hex_76.hex_1e.Thm_GlobalTheory_ExportSeries_isIntM_smul_cA
import Theorems.hex_17.hex_b2.Thm_GlobalTheory_ExportSeries_isHalf_smul
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_ExportSeries_Base_admitted_mono
import Theorems.hex_53.hex_78.Thm_GlobalTheory_ExportSeries_PlacesOK_isOrthSum
import Theorems.hex_77.hex_00.Thm_GlobalTheory_ExportSeries_PlacesOK_mono
import Theorems.hex_f1.hex_39.Thm_GlobalTheory_ExportSeries_RestrictHalfModel_isHalf_smul
import Theorems.hex_b6.hex_2e.Thm_GlobalTheory_ExportSeries_SplitSet_mono
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_ExportSeries_UnivTwist_Good_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_40.hex_b5.Thm_GlobalTheory_PlaceVec_frMapAdj_add
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Classical
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Classical
open GlobalTheory GlobalTheory.ExportSeries
open GlobalTheory.PlaceModel GlobalTheory.AdelicLatMove
variable {D : D7}
namespace GlobalTheory.ExportSeries
theorem _root_.solution {S T : HSp D} {F : Frame S T} (hF : F.Good) {Pg Qa Qb : Finset (Pl D.host.E)} (h : PlacesOK Pg Qa)
    (hQ : Qb ⊆ Qa) {x : WO S T} (hx : IsHalf (halfIdem Pg Qa) x) :
    (IsIntM (frMapAdj S T F.βS F.βT x) ∧ IsIntM (frMapO S T F.βS F.βT x)) ↔
      (IsIntM (frMapAdj S T F.βS F.βT (halfIdem Pg Qb • x)) ∧ IsIntM (frMapO S T F.βS F.βT (halfIdem Pg Qb • x)) ∧
        idem (Qa \ Qb) • x ∈ F.lat) := by
  have hR := h.empty_sdiff (Qb := Qb)
  have ha' := (h.mono hQ).isOrthSum.1.idem
  have hb := idem_mul_self_of hR
  have hxe : x = halfIdem Pg Qb • x + idem (Qa \ Qb) • x := by
    rw [← add_smul, ← halfIdem_eq_add hQ]
    exact (Matrix.ext fun i j => hx i j).symm
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, mem_lat_of_isIntM_half hF hR (isHalf_smul hb x) ?_⟩
    · rw [frMapAdj_smul]; exact isIntM_smul_cA ha' h1
    · rw [frMapO_smul]; exact isIntM_smul ha' h2
    · rw [frMapO_smul]; exact isIntM_smul hb h2
  · rintro ⟨k1, k2, k3⟩
    obtain ⟨o, d⟩ := isIntM_of_mem_lat_half hF hR (isHalf_smul hb x) k3
    rw [hxe, GlobalTheory.PlaceVec.frMapAdj_add, frMapO_add']
    exact ⟨fun i j => add_mem (k1 i j) (d i j), fun i j => add_mem (k2 i j) (o i j)⟩
end GlobalTheory.ExportSeries
