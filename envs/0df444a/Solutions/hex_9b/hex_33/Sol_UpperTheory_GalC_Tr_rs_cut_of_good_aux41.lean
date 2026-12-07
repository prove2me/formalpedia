-- Prove2me | solution 1 for UpperTheory.GalC.Tr.rs_cut_of_good_aux41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:32:27.12849+00:00
-- url     : https://prove2.me/submissions/d04faf30-eb60-42c9-b958-1c159f3504a6

import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PartsGive
import Definitions.hex_18.hex_c0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NoG4Restrict
import Definitions.hex_86.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleResidualTameEigenvalues
import Definitions.hex_b4.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GaloisAdmissibleOfRestrictedCmDatum
import Definitions.hex_44.hex_af.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AdmissibleSevenRestrict
import Theorems.hex_ae.hex_9d.Thm_UpperTheory_GalC_Tr_rsA_cut_of_aux41
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_36.hex_4d.Thm_GlobalTheory_NRows_Inputs_typeNZ
import Theorems.hex_32.hex_90.Thm_GlobalTheory_NRows_LinkedInputs_typeNZ
import Theorems.hex_14.hex_ce.Thm_GlobalTheory_NRows_Parts_h41
import Theorems.hex_7f.hex_33.Thm_UpperTheory_GalC_Tr_eigC_eq
import Theorems.hex_39.hex_6e.Thm_UpperTheory_GalC_Tr_rowsB_cut
import Theorems.hex_76.hex_33.Thm_UpperTheory_GalC_Tr_rowsC_cut
import Theorems.hex_85.hex_40.Thm_UpperTheory_GalC_Tr_zg_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Tr
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.NRows
variable {D : D7} {c : CutD D}
namespace UpperTheory.GalC.Tr
theorem _root_.solution (hc : c.Good) (h41 : _root_.Formalism.MainNotions.SumRepresentations.provisionFortyOne D) (h : _root_.GlobalTheory.NRows.PointConditions' D) : _root_.GlobalTheory.NRows.PointConditions' (cut D c) :=
  { a := _root_.UpperTheory.GalC.Tr.rsA_cut_of_aux41 h41 h.a, b := rowsB_cut h.b, c := rowsC_cut hc h.c
    typeNZ := fun i x hx F hF => h.typeNZ i.1 x.1 ((zg_iff i x).1 hx) F (eigC_eq i x ▸ hF)
    rank := fun L => h.rank (ledBack L) }
end UpperTheory.GalC.Tr
