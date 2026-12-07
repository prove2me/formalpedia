-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.GelP.act_mem_CE_of_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:53:01.745476+00:00
-- url     : https://prove2.me/submissions/2a9acf6f-9dc9-4376-9cc3-efb2a78626b2

import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_64.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariantStatement
import Definitions.hex_f6.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHoldsStatement
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
import Theorems.hex_1a.hex_9c.Thm_PositivityTheory_Rg_BcB_CG_GelP_act_mem_CE
import Theorems.hex_62.hex_dc.Thm_PositivityTheory_Rg_BcB_CG_GelP_mult_contDiffOn
import Theorems.hex_5e.hex_9b.Thm_PositivityTheory_Rg_BcB_CG_GelP_mult_left_equivariant
import Theorems.hex_57.hex_d2.Thm_PositivityTheory_Rg_BcB_CG_mult_exists_lg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.GelP
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {M : KMod n} {k : Mat n → (M.V →L[ℂ] M.V)} {val : Inf n → ℂ} {T : ℝ}
namespace PositivityTheory.Rg.BcB.CG.GelP
theorem _root_.solution (h : IsMult μ M k val T) {F : Mat n → M.V} (hF : ContinuousOn F (GLs n)) :
    act μ M k F ∈ CE M := by
  obtain ⟨R, hR⟩ := mult_exists_lg h
  exact act_mem_CE μ M (mult_contDiffOn μ h) hR (mult_left_equivariant μ h) hF
end PositivityTheory.Rg.BcB.CG.GelP
