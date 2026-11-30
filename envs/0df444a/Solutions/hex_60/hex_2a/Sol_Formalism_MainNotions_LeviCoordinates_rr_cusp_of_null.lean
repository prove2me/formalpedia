-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.rr_cusp_of_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:46:52.149759+00:00
-- url     : https://prove2.me/submissions/58204e0a-a10e-481d-b2be-bcda3287fa42

import Definitions.hex_c7.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain
import Definitions.hex_8c.hex_36.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionCountCuspOfTrivialIdempotent
import Theorems.hex_8e.hex_be.Thm_Formalism_MainNotions_LeviCoordinates_rr_ae_ae_mul
import Theorems.hex_ef.hex_e6.Thm_Formalism_MainNotions_LeviCoordinates_rr_ext_null
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_sigmaFinite
import Theorems.hex_e0.hex_29.Thm_Formalism_MainNotions_LeviCoordinates_rr_secondCountable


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
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hd : RegData X) (Fv : X.L2) (h0 : (Fv : X.I.GA → ℂ) =ᵐ[X.μ] 0) :
    X.I.IsCuspFn (X.I.muA X.μf) (X.I.ext Fv) := by
  intro W _ ν hν
  have hz := rr_ext_null X hd Fv h0
  obtain ⟨hH, -, -⟩ := hd
  have := hH
  have : SecondCountableTopology X.I.Gf := rr_secondCountable X.I X.μf
  have : (X.I.muA X.μf).IsMulLeftInvariant := rr_muA_left X.I X.μf
  have : SigmaFinite (X.I.muA X.μf) := rr_muA_sigmaFinite X.I X.μf
  have : IsFiniteMeasure ν := hν.1
  filter_upwards [rr_ae_ae_mul (X.I.muA X.μf) ν hz] with x hx
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hx] with m hm
  by_contra hne
  exact hm hne
end Formalism.MainNotions.LeviCoordinates
