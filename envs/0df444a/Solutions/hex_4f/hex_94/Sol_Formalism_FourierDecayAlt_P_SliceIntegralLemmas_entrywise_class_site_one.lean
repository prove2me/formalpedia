-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceIntegralLemmas.entrywise_class_site_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:52:14.104495+00:00
-- url     : https://prove2.me/submissions/f32959f1-654b-4191-9a26-b1ea0b878a75

import Definitions.hex_02.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodCongr
import Definitions.hex_26.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntrywiseClassWordTransfer
import Theorems.hex_89.hex_d3.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_entrywise_class_word_transfer
import Theorems.hex_f0.hex_e9.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_cd_id
import Theorems.hex_2c.hex_c1.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_conj
import Theorems.hex_10.hex_a9.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_inv
import Theorems.hex_eb.hex_a9.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_ok_neg
import Theorems.hex_a5.hex_4d.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_ok_opM
import Theorems.hex_c3.hex_51.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_ok_opP
import Theorems.hex_32.hex_ab.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_ok_opPb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (ℓ : X → E →L[ℂ] E)
variable {μ ℓ}
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
theorem _root_.solution (hℓ : Continuous ℓ) (κ : ℂ) (w : List (Wd.Letter ℂ S)) :
    EntrywiseClass μ ℓ (Wd.bT (site1 (E := E) κ) w) :=
  entrywise_class_word_transfer hℓ _ ⟨ok_opP hℓ κ, ok_neg (ok_opPb hℓ κ)⟩ ⟨ok_opM _ cd_id, ok_opM _ cd_conj⟩
    ⟨ok_opM _ cd_inv, ok_opM _ cd_conjinv⟩ w
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas
