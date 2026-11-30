-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_extMeas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:16:11.384992+00:00
-- url     : https://prove2.me/submissions/4d5d2953-5367-41e6-b7c7-732e80775b58

import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkbLeOneAddSq
import Definitions.hex_18.hex_ad.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkpCoefCont
import Definitions.hex_b3.hex_e4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReducedFacts
import Theorems.hex_08.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_rr_FD_of
import Theorems.hex_fc.hex_79.Thm_Formalism_MainNotions_LeviCoordinates_rr_N_null
import Theorems.hex_ea.hex_e2.Thm_Formalism_MainNotions_LeviCoordinates_rr_exists_meas_rep
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_49.hex_f4.Thm_Formalism_MainNotions_LeviCoordinates_rr_rep_eq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hd : RegData X) : cu.ExtMeas X := by
  intro T _ _ Fv _
  obtain ⟨hH, hF, -⟩ := hd
  have : (X.I.muA X.μf).IsMulLeftInvariant := rr_muA_left X.I X.μf
  have hfd := rr_FD_of X.I X.μf X.fund hF
  obtain ⟨r, hrm, hr⟩ := rr_exists_meas_rep hfd
  have hN : cu_mu X (rr_N (rr_GF X.I) X.fund) = 0 := rr_N_null hfd
  refine (((Lp.stronglyMeasurable Fv).comp_measurable hrm).aestronglyMeasurable).congr ?_
  filter_upwards [compl_mem_ae_iff.2 hN] with z hz
  obtain ⟨γ, h1, h2, h3⟩ := hr z
  show (Fv : X.I.GA → ℂ) (r z) = (Fv : X.I.GA → ℂ) (rr_rep X.I.GFset X.fund z)
  rw [h2, show rr_rep X.I.GFset X.fund z = γ * z from rr_rep_eq hfd hz h1 h3]
end Formalism.MainNotions.LeviCoordinates
