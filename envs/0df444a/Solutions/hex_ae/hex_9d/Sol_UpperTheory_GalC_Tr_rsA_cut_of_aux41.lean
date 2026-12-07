-- Prove2me | solution 1 for UpperTheory.GalC.Tr.rsA_cut_of_aux41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:12:02.689657+00:00
-- url     : https://prove2.me/submissions/d64d0d51-f5b5-4719-b44e-f9fac2dbdfef

import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PartsGive
import Definitions.hex_18.hex_c0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NoG4Restrict
import Definitions.hex_86.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleResidualTameEigenvalues
import Definitions.hex_b4.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GaloisAdmissibleOfRestrictedCmDatum
import Definitions.hex_44.hex_af.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AdmissibleSevenRestrict
import Theorems.hex_c6.hex_0d.Thm_UpperTheory_GalC_Tr_admissible_seven_restrict_alt
import Theorems.hex_14.hex_ce.Thm_GlobalTheory_NRows_Parts_h41
import Theorems.hex_dc.hex_2c.Thm_UpperTheory_GalC_Tr_galois_admissible_of_restricted_cmDatum
import Theorems.hex_e3.hex_ff.Thm_UpperTheory_GalC_Tr_no_g4_restrict_alt
import Theorems.hex_af.hex_b8.Thm_UpperTheory_GalC_Tr_tie0_cut_of_tie0
import Theorems.hex_32.hex_f6.Thm_UpperTheory_GalN_temp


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
theorem _root_.solution (h41 : _root_.Formalism.MainNotions.SumRepresentations.provisionFortyOne D) (h : _root_.GlobalTheory.NRows.RowsAAlt D) : _root_.GlobalTheory.NRows.RowsAAlt (cut D c) :=
  { tieLab := h.tieLab, hecke := h.hecke, tie0 := tie0_cut_of_tie0 h.tie0, a2 := _root_.UpperTheory.GalC.Tr.galois_admissible_of_restricted_cmDatum h.a2, an1 := h.an1, an2 := h.an2
    a5 := h.a5, temp := _root_.UpperTheory.GalC.Tr.admissible_seven_restrict_alt h.temp, g4p := _root_.UpperTheory.GalC.Tr.no_g4_restrict_alt h41 h.g4p, gsp := h.gsp }
end UpperTheory.GalC.Tr
