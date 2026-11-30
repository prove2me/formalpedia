-- Prove2me | solution 1 for LevelTowerAlt.MuBd.Gr.of_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:06:29.153228+00:00
-- url     : https://prove2.me/submissions/e17f6f74-82ed-4c64-870c-7ee4694b81ee

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Asymptotics
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements
open scoped ComplexOrder
open LevelTowerAlt LevelTowerAlt.MuBd
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {l : Filter V} {L E : V → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace LevelTowerAlt.MuBd
namespace Gr
theorem _root_.solution {t₀ : V} (hl : l ≤ 𝓝 t₀) (hL : (fun _ => (1 : ℝ)) =O[l] L) (hE : (fun _ => (1 : ℝ)) =O[l] E)
    {f : V → F} (hf : ContDiffAt ℝ 1 f t₀) : Gr l L E f :=
  ⟨((hf.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero).filter_mono hl,
    ((hf.continuousAt.isBigO_one ℝ).mono hl).trans hL,
    ((((hf.fderiv_right (m := 0) (by simp)).continuousAt).isBigO_one ℝ).mono hl).trans hE⟩
end Gr
end LevelTowerAlt.MuBd
