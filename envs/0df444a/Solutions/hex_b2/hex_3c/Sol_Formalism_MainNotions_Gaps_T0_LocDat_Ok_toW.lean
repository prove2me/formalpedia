-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.LocDat.Ok.toW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:10:23.952615+00:00
-- url     : https://prove2.me/submissions/5f4b96cc-0028-4197-91c6-e96294678e13

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Theorems.hex_08.hex_a1.Thm_Formalism_MainNotions_Gaps_T0_LocDat_InTie_toW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Formalism.MainNotions.Gaps.T0.LocDat
variable {X : PJ D B P j} {ka : WeightFamilies.Wt D j} {la : HeightOneSpectrum (𝓞 B.KO)} (L : LocDat X ka la)
variable {L}
namespace Formalism.MainNotions.Gaps.T0.LocDat
namespace Ok
theorem _root_.solution {S : Scal B} {wL wF : WeightFamilies.Wt D j} {T e : ℕ} (h : L.Ok S wL wF T e) :
    L.OkW S wL wF T e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact (show _ ∧ _ ∧ _ ∧ _ from ⟨h1, h2, InTie.toW h3, h4⟩)
end Ok
end Formalism.MainNotions.Gaps.T0.LocDat
