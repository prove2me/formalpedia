-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology.kRowInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:45:35.552374+00:00
-- url     : https://prove2.me/submissions/f5efeeb1-1ca4-430c-b7b8-f2fb13a6aa2e

import Definitions.hex_39.hex_19.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_StatBKInIso
import Definitions.hex_18.hex_2b.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_PropLocGKOf
import Definitions.hex_83.hex_96.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_ShapeRowProofs_BkInRow
import Theorems.hex_a5.hex_54.Thm_ReciprocityTheory_ChartRestriction_T2_continuousH1_toH1_injective
import Theorems.hex_0d.hex_21.Thm_ReciprocityTheory_ChartRestriction_T2_transportH1_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.T2
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc RealLatG fracBilinear)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
namespace Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
theorem _root_.solution : StatKRowInj := by
  intro O _ _ _ _ _ _ _ VT VT' _ _ _ _ _ _ _ _ _ _ G _ _ D M _ _ ρM u hu
  exact (ReciprocityTheory.ChartRestriction.T2.transportH1_injective (MulEquiv.refl G) u ρM D.ρA hu).comp
    (ReciprocityTheory.ChartRestriction.T2.continuousH1_toH1_injective D.ρA)
end Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
