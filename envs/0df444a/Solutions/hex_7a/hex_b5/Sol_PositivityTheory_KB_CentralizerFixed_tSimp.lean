-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.tSimp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:08:06.267807+00:00
-- url     : https://prove2.me/submissions/1bf039d6-6e1f-40d2-9fcc-bfe71f0d5de3

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_2a.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_RealSmulPosSemidef
import Theorems.hex_4c.hex_b2.Thm_PositivityTheory_KB_CentralizerFixed_simplex_meas
import Theorems.hex_b3.hex_17.Thm_PositivityTheory_KB_CentralizerFixed_simplex_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution : TSimp := by
  intro L _ _ N q
  refine ⟨fun y t h0 h1 => simplex_mem y t h0 h1, fun ω g hg y => ?_⟩
  unfold intP intS
  refine setIntegral_congr_fun (simplex_meas q) fun t ht => ?_
  have hp := simplex_mem y t ht.1 ht.2
  have := congrArg (fun f => f fun j => (y j.succ).1 - (y 0).1) (hg _ hp)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at this
  rw [← this]
  have hs : ∀ k : Pos L N, (g • k).1 = actL g k.1 := fun k => rfl
  simp only [hs, map_add, map_sum, map_smul, map_sub]
  congr 1
  funext j
  simp [map_sub]
end PositivityTheory.KB.CentralizerFixed
