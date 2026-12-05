-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.expLie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:36.775653+00:00
-- url     : https://prove2.me/submissions/a1bba184-aeeb-4fc9-ad58-0ad646e91bdf

import Definitions.hex_37.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_RcCongr
import Definitions.hex_84.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_MapsToUpToSign
import Definitions.hex_10.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FactorL
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_5c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_TopHolPf
import Theorems.hex_ef.hex_2f.Thm_PositivityTheory_Rg_Sw_HSt_inG_exp_of_lie
import Theorems.hex_e7.hex_54.Thm_PositivityTheory_Rg_Sw_HSt_lie_half1
import Theorems.hex_6d.hex_fb.Thm_PositivityTheory_Rg_Sw_HSt_lie_half2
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
theorem solution (x Z : M2 n) (t : ℝ) (hx : InG x) :
    InG (x * NormedSpace.exp ((t : ℂ) • ((1 / 2 : ℂ) • (Z + sig Z)))) ∧
      InG (x * NormedSpace.exp ((t : ℂ) • ((1 / (2 * Complex.I)) • (Z - sig Z)))) := by
  have hmul : ∀ {a b : M2 n}, InG a → InG b → InG (a * b) := fun {a b} ha hb => by
    unfold InG at *
    calc (a * b)ᴴ * JJ n * (a * b) = bᴴ * (aᴴ * JJ n * a) * b := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = JJ n := by rw [ha, hb]
  exact ⟨hmul hx (inG_exp_of_lie (lie_half1 Z t)), hmul hx (inG_exp_of_lie (lie_half2 Z t))⟩
