-- Prove2me | solution 1 for GlobalTheory.ThetaFrameCompare.frame_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:03:34.376573+00:00
-- url     : https://prove2.me/submissions/df6e8dc2-161f-4b11-bc77-e5b08f29d9a7

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Theorems.hex_53.hex_5d.Thm_GlobalTheory_ThetaFrameCompare_exists_unit_of_isGenAt
import Theorems.hex_c3.hex_89.Thm_GlobalTheory_ThetaFrameCompare_isGenAt_scalSec
import Theorems.hex_53.hex_29.Thm_GlobalTheory_ThetaFrameCompare_exists_unit_of_isGenOver
import Theorems.hex_08.hex_a2.Thm_GlobalTheory_ThetaFrameCompare_genMatch_scal
import Theorems.hex_fa.hex_63.Thm_GlobalTheory_ThetaFrameCompare_FrameUniform_frameGiven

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {T : CDVR} {x : Sp T.Fr ⟶ Xo.X} {G : SAB H (Sp T.V)}
namespace GlobalTheory.ThetaFrameCompare
theorem _root_.solution {t₀ : SAB H (Sp T.Fr)} (n₁ : SABMap t₀ Xo.univ.t x)
    (n₂ : SABMap t₀ G (spMap (algebraMap T.V T.Fr))) :
    FrameUniform x G ↔ FrameGiven x G ∧ ∃ s₀, IsGenAt x s₀ := by
  refine ⟨fun h => ⟨h.frameGiven, ?_⟩, fun ⟨h, s₀, h₀⟩ => ?_⟩
  · obtain ⟨θ, -, h⟩ := h
    obtain ⟨s, -, hs, -⟩ := h t₀ n₁ n₂
    exact ⟨s, hs⟩
  · obtain ⟨θ, -, hθ, -⟩ := h t₀ n₁ n₂ s₀ h₀
    refine ⟨θ, hθ, fun t' m₁ m₂ => ?_⟩
    obtain ⟨θ', s, hθ', hm, hs, -⟩ := h t' m₁ m₂ s₀ h₀
    obtain ⟨u, hu⟩ := exists_unit_of_isGenOver hθ hθ'
    have hs' := isGenAt_scalSec hs (Units.map (algebraMap T.V T.Fr).toMonoidHom u)
    exact ⟨_, genMatch_scal hm u hu, hs', fun s₁ h₁ => exists_unit_of_isGenAt hs' h₁⟩
end GlobalTheory.ThetaFrameCompare
