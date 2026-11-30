-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.restEdge_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:31:48.878179+00:00
-- url     : https://prove2.me/submissions/7786e022-1901-4572-9248-22c2b8805c53

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne
import Definitions.hex_e6.hex_ec.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleZpowMono
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_87.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_InitialLevelMonoWeights
import Theorems.hex_d0.hex_01.Thm_Formalism_MainNotions_Pf14_edgeStep_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ)
    (hR3 : SourcesRealisable D CLa Ck Crk Cdeg CLa' CD Csz)
    (hRC : RestCloud D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) :
    RestEdge D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 := by
  intro hA h14a h14b
  obtain ⟨C₂, _, hL3⟩ := hR3 hA h14a
  obtain ⟨Ct0, CD1, C₃, h0, h1, _, hCl⟩ := hRC hA h14a h14b
  exact edgeStep_of D CLa Ck Crk Cdeg hA Ct0 CD1 C₂ C₃ h0 h1 hL3 hCl
end Formalism.MainNotions.Pf14
