-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.local_first_layer_agreement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:50:17.463898+00:00
-- url     : https://prove2.me/submissions/fdaa5741-94da-4cb9-896f-5511bf39f184

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution : LocalFirstLayerAgreement := by
  intro eps Fm x e m pt A G cHH Dh ell N TT T2 a w h u0
  obtain ⟨hu, h1, h2, h3, h4, h5, h6, h7⟩ := h u0
  exact ⟨fun u => hu u, h1, h2, h3, h4, h5, h6, h7⟩
end Formalism.L2.GlobalTheoryTheory.FamRec
