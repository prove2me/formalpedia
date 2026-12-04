-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.rowBound_or
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:00:02.385727+00:00
-- url     : https://prove2.me/submissions/3325b4b3-fb6a-4b9d-b4a8-ac62e7ff6c6a

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
open Formalism.MainNotions.BridgeLemma
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution (T : TermTie D) {large₂ : SizeData₂ D} {u u' : D.what₂.Word} {C1 : ℝ} (L : LoopTie D large₂ T u u' C1)
    {Q₁ Q₂ : D.s.Pair u u' → Prop} {B₁ B₂ : ℝ} (h₁ : RowBound T L Q₁ B₁) (h₂ : RowBound T L Q₂ B₂) :
    RowBound T L (fun p => Q₁ p ∨ Q₂ p) (B₁ + B₂) := by
  intro S hS
  classical
  rw [← Finset.sum_filter_add_sum_filter_not S Q₁, mul_add]
  refine add_le_add (h₁ _ fun p hp => (Finset.mem_filter.1 hp).2) (h₂ _ fun p hp => ?_)
  obtain ⟨hpS, hn⟩ := Finset.mem_filter.1 hp
  exact (hS p hpS).resolve_left hn
end Formalism.L2.SG.LoopTieOf
