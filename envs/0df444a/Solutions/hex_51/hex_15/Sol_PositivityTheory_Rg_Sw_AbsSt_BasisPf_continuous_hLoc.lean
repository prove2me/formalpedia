-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.BasisPf.continuous_hLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:53:42.670023+00:00
-- url     : https://prove2.me/submissions/26893077-aef4-465e-bf43-7dff9e730b6e

import Mathlib
import Definitions.hex_21.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FlatEq
import Definitions.hex_16.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BasisA
import Theorems.hex_f5.hex_4e.Thm_PositivityTheory_Rg_Sw_AbsSt_BasisPf_continuous_mR
import Theorems.hex_f7.hex_47.Thm_PositivityTheory_Rg_Sw_AbsSt_BasisPf_continuous_first_cayley_block_map
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.BasisPf
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.BasisPf
theorem _root_.solution (hD : CayleyBlocksInvertible) : Continuous (hLoc (n := n)) := by
  unfold hLoc
  refine Continuous.inv₀ ?_ fun g => ?_
  · exact (((continuous_first_cayley_block_map.comp continuous_mR).matrix_det).norm).pow 2
  · have : (u1 (mR g)).det ≠ 0 := (hD n g).1
    positivity
end PositivityTheory.Rg.Sw.AbsSt.BasisPf
