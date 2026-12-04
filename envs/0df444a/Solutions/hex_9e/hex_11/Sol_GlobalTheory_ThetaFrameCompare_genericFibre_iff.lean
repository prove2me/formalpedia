-- Prove2me | solution 1 for GlobalTheory.ThetaFrameCompare.genericFibre_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:30:43.190767+00:00
-- url     : https://prove2.me/submissions/8ae1a073-893b-48e4-8bf5-40e4a0966342

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_ThetaFrameCompare_exists_coeffMap
import Theorems.hex_22.hex_49.Thm_GlobalTheory_ThetaFrameCompare_exists_tied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ThetaFrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ThetaFramePullback
namespace GlobalTheory.ThetaFrameCompare
theorem _root_.solution : GenericFibre ↔ GenFibreAll := by
  constructor
  · intro h E _ _ _ H Dw l Xo c T io O _ β Y yt z hz _ G m
    obtain ⟨⟨t', ⟨m₂⟩⟩, h₂⟩ := h E H Dw l Xo c O β Y T yt z _ ⟨hz, rfl⟩ G m
    obtain ⟨m₁, -⟩ := h₂ t' m₂
    exact ⟨t', m₁, m₂, trivial⟩
  · rintro h E _ _ _ H Dw l Xo c O _ β Y T ξ z x ⟨hz, rfl⟩ G mG
    obtain ⟨io, hio⟩ := exists_coeffMap z
    obtain ⟨t', -, m₂, -⟩ := h E H Dw l Xo c T io O β Y ξ z hz hio G mG
    exact ⟨⟨t', ⟨m₂⟩⟩, exists_tied Y hz mG⟩
end GlobalTheory.ThetaFrameCompare
