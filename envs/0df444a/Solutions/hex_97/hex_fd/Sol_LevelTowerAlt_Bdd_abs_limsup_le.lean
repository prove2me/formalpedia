-- Prove2me | solution 1 for LevelTowerAlt.Bdd.abs_limsup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:57:09.339503+00:00
-- url     : https://prove2.me/submissions/1e7a1dc9-dc6f-4d29-9705-66a8bac04fa2

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocalStatement
import Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv limsupExt molli shrink polyMax)
open LevelTowerAlt LevelTowerAlt.Bdd
namespace LevelTowerAlt.Bdd
theorem _root_.solution {α : Type} {l : Filter α} [l.NeBot] {g : α → ℝ} {C : ℝ}
    (hg : ∀ᶠ x in l, |g x| ≤ C) : |limsup g l| ≤ C :=
  abs_le.2 ⟨le_limsup_of_frequently_le (hg.mono fun _ h => (abs_le.1 h).1).frequently
      (isBoundedUnder_of_eventually_le (hg.mono fun _ h => (abs_le.1 h).2)),
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le l (hg.mono fun _ h => (abs_le.1 h).1))
      (hg.mono fun _ h => (abs_le.1 h).2)⟩
end LevelTowerAlt.Bdd
