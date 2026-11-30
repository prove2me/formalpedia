-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.exists_large_constants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:23:29.831654+00:00
-- url     : https://prove2.me/submissions/8aaa56cb-eddd-47af-a05c-d16c24e1b7df

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (C6 C : ℝ) (hC : 0 ≤ C) :
    ∃ (K : Formalism.MainNotions.G.Consts) (ce : ErrC), CLarge C6 C K ce ∧ K.Nonneg ∧ ce.Large := by
  refine ⟨{ La := 0, rho := 0, kII := 0, tII := 0, DII := 0, szII := 0, kII' := 0, DI := 0,
            kappaThresholdOne := 0, kappaThresholdTwo := 0, kI := 0, dl1 := 3 * C, dl2 := 0, Pr1 := 0, CN := 0 },
    { c6 := max C6 12, dig := max (3 * C) 3, g := 10 }, ?_, ?_, ?_⟩
  · refine ⟨hC, le_max_left _ _, ?_, ?_, le_rfl, le_max_left _ _⟩
    · show 3 * C ≤ 1 + 3 * C
      linarith
    · show (0 : ℝ) ≤ 3 * C
      linarith
  · unfold Consts.Nonneg
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_,
      le_rfl, le_rfl, le_rfl⟩
    show (0 : ℝ) ≤ 3 * C
    linarith
  · unfold ErrC.Large
    exact ⟨le_max_right _ _, le_max_right _ _, le_rfl⟩
end Formalism.MainNotions.DIV.Inh
