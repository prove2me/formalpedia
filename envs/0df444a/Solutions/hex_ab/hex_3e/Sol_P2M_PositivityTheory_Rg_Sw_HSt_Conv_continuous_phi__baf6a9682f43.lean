-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_HSt_Conv_continuous_phi__baf6a9682f43
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:30:34.172358+00:00
-- url     : https://prove2.me/submissions/6f809a27-b8fb-4942-8165-23d8c358786b

import Mathlib
import Definitions.hex_37.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_RcCongr
import Definitions.hex_ad.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_Nonzero
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Definitions.hex_bc.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RightConn
import Definitions.hex_66.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_IntegralRestrictC
import Theorems.hex_ff.hex_c7.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_hLoc
import Theorems.hex_57.hex_be.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_weight_factor
import Theorems.hex_ea.hex_de.Thm_PositivityTheory_Rg_Sw_AbsSt_detU1
import Theorems.hex_47.hex_77.Thm_PositivityTheory_Rg_Sw_HSt_Conv_hLoc_slit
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.Conv
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.GRH
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution (m : ℕ) (e : ℤ) :
    Continuous fun p : GR n × ℂ => phi m e p.2 p.1 := by
  unfold phi
  refine ((Vac.continuous_weight_factor detU1 m 0 e).comp continuous_fst).mul ?_
  exact (Complex.continuous_ofReal.comp ((Vac.continuous_hLoc detU1).comp continuous_fst)).cpow continuous_snd
    fun p => hLoc_slit p.1
