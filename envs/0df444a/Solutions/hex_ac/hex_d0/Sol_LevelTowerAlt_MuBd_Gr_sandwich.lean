-- Prove2me | solution 1 for LevelTowerAlt.MuBd.Gr.sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:23:14.913738+00:00
-- url     : https://prove2.me/submissions/fc9c530a-b4d8-444e-aa75-8a6c3a713cfb

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
import Theorems.hex_29.hex_23.Thm_LevelTowerAlt_MuBd_Gr_clm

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
local notation "𝟙" => (fun _ => (1 : ℝ))
namespace LevelTowerAlt.MuBd
namespace Gr
theorem _root_.solution {n : ℕ} {A B : V → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ p q, Gr l 𝟙 E fun t => A t p q)
    (hB : ∀ p q, Gr l 𝟙 E fun t => B t p q) (p q : Fin n) : Gr l 𝟙 E fun t => ((A t)ᴴ * B t * A t) p q := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Gr.sum _ fun k _ => (Gr.sum _ fun i _ =>
    (Gr.clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hA i p)).mul (hB i k)).mul (hA k q)
end Gr
end LevelTowerAlt.MuBd
