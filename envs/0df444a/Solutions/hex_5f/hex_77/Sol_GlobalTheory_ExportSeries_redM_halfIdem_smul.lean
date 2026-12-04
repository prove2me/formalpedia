-- Prove2me | solution 1 for GlobalTheory.ExportSeries.redM_halfIdem_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:08:21.614492+00:00
-- url     : https://prove2.me/submissions/a4708922-6a5b-4563-84e7-db0e21395e50

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_36.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictHalfApply
import Definitions.hex_68.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceModelCompRestrictToHalfLatticeIndicatorStatement
import Definitions.hex_62.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdeleCMMemIntegralOfIdempotentStatement
import Definitions.hex_60.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatricesIntegralOfMemCompletedLatticeStatement
import Definitions.hex_f0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletedLatticeOfFrameMatrixIntegralStatement
import Definitions.hex_4a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatrixReductionEqOfHalfIdempotentSubsetStatement
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlaces
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_5d.hex_a2.Thm_GlobalTheory_T_frameMatrixReduction_eq_of_halfIdempotent_subset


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
open GlobalTheory GlobalTheory.ExportSeries
open GlobalTheory.PlaceModel
variable {D : D7}
namespace GlobalTheory.ExportSeries
theorem _root_.solution {S T : HSp D} (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))
    {Pg Qa Qb : Finset (Pl D.host.E)} (hP : PlacesOK Pg Qa) (hQ : Qb ⊆ Qa) {x : WO S T}
    (hx : IsHalf (halfIdem Pg Qa) x) (h1 : IsIntM (frMapAdj S T βS βT x)) (h2 : IsIntM (frMapO S T βS βT x)) :
    (∀ PP ∈ Pg, redM PP (frMapAdj S T βS βT x) = redM PP (frMapAdj S T βS βT (halfIdem Pg Qb • x))) ∧
    (∀ PP ∈ Qb, redM PP (frMapO S T βS βT x) = redM PP (frMapO S T βS βT (halfIdem Pg Qb • x))) :=
  GlobalTheory.T.frameMatrixReduction_eq_of_halfIdempotent_subset βS βT hP hQ hx h1 h2
end GlobalTheory.ExportSeries
