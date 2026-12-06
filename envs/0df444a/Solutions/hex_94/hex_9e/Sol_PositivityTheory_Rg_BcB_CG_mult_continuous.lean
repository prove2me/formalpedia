-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.mult_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:37:52.756021+00:00
-- url     : https://prove2.me/submissions/b9bb4ea5-7b44-4756-9ebb-681a157f6ec4

import Definitions.hex_ee.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntZero
import Definitions.hex_12.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevelStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Theorems.hex_f9.hex_5c.Thm_PositivityTheory_Rg_BcB_CG_val_mem_GLs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {n : ℕ}
variable [MeasurableSpace (G n)] {μ : Measure (G n)} {M : KMod n} {k : Mat n → (M.V →L[ℂ] M.V)}
  {val : Inf n → ℂ} {T : ℝ}
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution (h : IsMult μ M k val T) : Continuous fun y : G n => k y.val := by
  obtain ⟨m, c, w, g, ks, hks, hk, -⟩ := h
  have e : (fun y : G n => k y.val) = fun y => ∑ i, c i • ks i y.val :=
    funext fun y => hk _ (val_mem_GLs y)
  rw [e]
  exact continuous_finsetSum _ fun i _ =>
    ((hks i).2.1.continuousOn.comp_continuous Units.continuous_val val_mem_GLs).const_smul (c i)
end PositivityTheory.Rg.BcB.CG
