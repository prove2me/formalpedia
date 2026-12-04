-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.sig_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:42:59.358166+00:00
-- url     : https://prove2.me/submissions/62158ca4-3db4-4f19-a1b7-f14e6c05fab7

import Definitions.hex_37.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_RcCongr
import Definitions.hex_84.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_MapsToUpToSign
import Definitions.hex_10.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FactorL
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_5c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_TopHolPf
import Theorems.hex_a8.hex_90.Thm_PositivityTheory_Rg_Sw_HSt_CR_sig_eq
import Theorems.hex_ef.hex_d0.Thm_PositivityTheory_Rg_Sw_HSt_CR_JJ_mul_JJ
import Theorems.hex_d0.hex_e6.Thm_PositivityTheory_Rg_Sw_LVs_II_JJ_conjTranspose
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution (X : M2 n) : (sig X)ᴴ = JJ n * X * JJ n := by
  rw [PositivityTheory.Rg.Sw.HSt.CR.sig_eq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    PositivityTheory.Rg.Sw.LVs.II.JJ_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

