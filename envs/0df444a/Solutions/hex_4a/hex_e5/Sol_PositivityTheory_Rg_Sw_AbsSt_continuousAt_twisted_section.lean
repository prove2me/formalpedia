-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.continuousAt_twisted_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:14:21.183753+00:00
-- url     : https://prove2.me/submissions/e5a2c894-9b47-4126-bc74-5112a6096d99

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
import Theorems.hex_57.hex_ad.Thm_PositivityTheory_Rg_Sw_AbsSt_continuous_first_cayley_block
import Theorems.hex_4f.hex_7b.Thm_PositivityTheory_Rg_Sw_AbsSt_continuous_second_cayley_block
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution {n : ℕ} (p q : ℕ) (e : ℤ) (M : M2 n) (h0 : M.det ≠ 0) (h1 : (u1 M).det ≠ 0)
    (h2 : (u2 M).det ≠ 0) : ContinuousAt (twistedScalarSection p q e) M := by
  unfold twistedScalarSection f0
  refine ContinuousAt.mul (ContinuousAt.zpow₀ (continuous_id.matrix_det).continuousAt e (Or.inl h0))
    (ContinuousAt.mul ?_ ?_)
  · exact ContinuousAt.zpow₀ ((continuous_first_cayley_block n).matrix_det).continuousAt _ (Or.inl h1)
  · exact ContinuousAt.zpow₀ ((continuous_second_cayley_block n).matrix_det).continuousAt _ (Or.inl h2)
end PositivityTheory.Rg.Sw.AbsSt
