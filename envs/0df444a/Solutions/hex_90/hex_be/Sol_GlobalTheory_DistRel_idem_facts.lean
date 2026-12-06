-- Prove2me | solution 1 for GlobalTheory.DistRel.idem_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:35:04.739582+00:00
-- url     : https://prove2.me/submissions/068dc6a2-a3ec-44ad-924d-054b7080d5a5

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlaces
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumHeckeIndicatorIntegralEqPrimitiveStatement
import Definitions.hex_d7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceChartFiniteAdeleTensorLevelsStatement
import Definitions.hex_b1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumUniversalDeterminantDatumCoeffEqPrimitiveStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinMapSplitPlaceUniformiserEqFrobeniusInvStatement
import Definitions.hex_89.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplitStatement
import Definitions.hex_33.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvNatPowRpowNegHalfEvenEqPow
import Theorems.hex_c1.hex_6b.Thm_GlobalTheory_DistRel_sdiff_erase
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_ExportSeries_Base_admitted_mono
import Theorems.hex_cd.hex_49.Thm_GlobalTheory_ExportSeries_PlacesOK_empty_sdiff
import Theorems.hex_53.hex_78.Thm_GlobalTheory_ExportSeries_PlacesOK_isOrthSum
import Theorems.hex_77.hex_00.Thm_GlobalTheory_ExportSeries_PlacesOK_mono
import Theorems.hex_b6.hex_2e.Thm_GlobalTheory_ExportSeries_SplitSet_mono
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_ExportSeries_UnivTwist_Good_mono
import Theorems.hex_27.hex_ad.Thm_GlobalTheory_ExportSeries_halfIdem_eq_add
import Theorems.hex_3c.hex_ad.Thm_GlobalTheory_ExportSeries_halfIdem_mul_idem
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ExportSeries_idem_mul_self_of
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.DistRel
variable {D : D7} {S T : HSp D}
open GlobalTheory.SplitHecke
open Classical
namespace GlobalTheory.DistRel
theorem _root_.solution (B : Base S T) {Q : Finset (Pl D.host.E)} (hQ : B.admitted Q) {P : Pl D.host.E} (hP : P ∈ Q) :
    halfIdem B.G.Pg (B.de.Q ∪ Q) = halfIdem B.G.Pg (B.de.Q ∪ Q.erase P) + idemAt P ∧
    halfIdem B.G.Pg (B.de.Q ∪ Q.erase P) * idemAt P = 0 ∧
    halfIdem B.G.Pg (B.de.Q ∪ Q.erase P) * cA D (idemAt P) = 0 ∧ idemAt P * idemAt P = idemAt P ∧
    halfIdem B.G.Pg (B.de.Q ∪ Q.erase P) * halfIdem B.G.Pg (B.de.Q ∪ Q.erase P) =
      halfIdem B.G.Pg (B.de.Q ∪ Q.erase P) ∧ PlacesOK ∅ ({P} : Finset (Pl D.host.E)) := by
  have hPd : P ∉ B.de.Q := fun h => Finset.disjoint_left.1 hQ.2 h hP
  have hsub : B.de.Q ∪ Q.erase P ⊆ B.de.Q ∪ Q := Finset.union_subset_union (subset_refl _) (Finset.erase_subset _ _)
  have hsd := sdiff_erase hP hPd
  have e1 := halfIdem_eq_add (Pg := B.G.Pg) hsub
  have hid : idem ((B.de.Q ∪ Q) \ (B.de.Q ∪ Q.erase P)) = idemAt P := by rw [hsd, idem, Finset.sum_singleton]
  rw [hid] at e1
  have h2 := halfIdem_mul_idem hQ.1 hsub
  rw [hid] at h2
  have h3 := idem_mul_self_of (hQ.1.empty_sdiff (Qb := B.de.Q ∪ Q.erase P))
  rw [hid] at h3
  have h1 := (hQ.1.mono hsub).isOrthSum.1.idem
  have h4 := hQ.1.isOrthSum.2
  rw [e1, map_add] at h4
  have h6 : cA D (halfIdem B.G.Pg (B.de.Q ∪ Q.erase P)) * cA D (idemAt P) = 0 := by rw [← map_mul, h2, map_zero]
  have h7 : cA D (idemAt P) * cA D (idemAt P) = cA D (idemAt P) := by rw [← map_mul, h3]
  have hPs : PlacesOK ∅ ({P} : Finset (Pl D.host.E)) := by
    have := hQ.1.empty_sdiff (Qb := B.de.Q ∪ Q.erase P)
    rwa [hsd] at this
  set a' := halfIdem B.G.Pg (B.de.Q ∪ Q.erase P)
  set e := idemAt P
  refine ⟨e1, h2, ?_, h3, h1, hPs⟩
  linear_combination (-cA D e) * h1 + (-(cA D e * cA D e)) * h2 + (a' * cA D e) * h4 + (-(a' * a') - a' * e) * h6 +
    (-(a' * a')) * h7
end GlobalTheory.DistRel
