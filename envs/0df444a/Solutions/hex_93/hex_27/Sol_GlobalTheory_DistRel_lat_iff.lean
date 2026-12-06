-- Prove2me | solution 1 for GlobalTheory.DistRel.lat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:27:24.579903+00:00
-- url     : https://prove2.me/submissions/97406d6a-0576-43d9-a774-558a58743909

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
import Theorems.hex_f1.hex_39.Thm_GlobalTheory_ExportSeries_RestrictHalfModel_isHalf_smul
import Theorems.hex_5f.hex_97.Thm_GlobalTheory_ExportSeries_frMapO_smul
import Theorems.hex_17.hex_b2.Thm_GlobalTheory_ExportSeries_isHalf_smul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_SplitScalar_isHalf_smul
import Theorems.hex_66.hex_a2.Thm_GlobalTheory_StepVec_frMapO_smul
import Theorems.hex_e9.hex_08.Thm_GlobalTheory_T_frameMatrices_integral_of_mem_completedLattice
import Theorems.hex_16.hex_01.Thm_GlobalTheory_T_mem_completedLattice_of_frameMatrix_integral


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
theorem _root_.solution {F : Frame S T} (hF : F.Good) {P : Pl D.host.E} (hPs : PlacesOK ∅ ({P} : Finset (Pl D.host.E)))
    (hee : idemAt P * idemAt P = idemAt P) {v : HeightOneSpectrum (𝓞 D.host.F)} (φv : Datum.EAf D →+* Fv D.host.F v)
    (hφ2 : ∀ N : Datum.EAf D, toEAf D (idemAt P) * N ∈ Formalism.L2.Herm.intAf D.host.F D.host.E ↔ IsInt (Ov D v) (φv N))
    (y : WO S T) : idemAt P • y ∈ F.lat ↔ IntM (Ov D v) ((frMapO S T F.βS F.βT y).map φv) := by
  have hid : idem ({P} : Finset (Pl D.host.E)) = idemAt P := by rw [idem, Finset.sum_singleton]
  have hh : IsHalf (idem ({P} : Finset (Pl D.host.E))) (idemAt P • y) := by rw [hid]; exact isHalf_smul hee y
  have hint : IsIntM (frMapO S T F.βS F.βT (idemAt P • y)) ↔ IntM (Ov D v) ((frMapO S T F.βS F.βT y).map φv) := by
    rw [frMapO_smul]
    exact forall₂_congr fun i j => hφ2 _
  rw [← hint]
  exact ⟨fun h => (GlobalTheory.T.frameMatrices_integral_of_mem_completedLattice hF hPs hh h).1, fun h => GlobalTheory.T.mem_completedLattice_of_frameMatrix_integral hF hPs hh h⟩
end GlobalTheory.DistRel
