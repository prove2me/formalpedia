-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.GelP.act_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:28:17.699155+00:00
-- url     : https://prove2.me/submissions/c94ad0e0-352e-4436-8628-474065ea7012

import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_64.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariantStatement
import Definitions.hex_f6.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHoldsStatement
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
import Theorems.hex_c2.hex_82.Thm_PositivityTheory_Rg_BcB_CG_GelP_contDiffOn_Iop
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_21.hex_be.Thm_GlobalTheory_CapelliCoef_IsCoef_smooth
import Theorems.hex_3e.hex_26.Thm_GlobalTheory_CompanionTheory_LengthGL_isOpen_GLs
import Theorems.hex_b6.hex_1d.Thm_GlobalTheory_CompanionTheory_RCalc_ByParts_val_mem_GLs
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_28.hex_22.Thm_GlobalTheory_CompanionTheory_WaveAll_isOpen_GLs
import Theorems.hex_0a.hex_0b.Thm_GlobalTheory_CompanionTheory_WaveK_Word_act_eq_Iop
import Theorems.hex_7f.hex_0e.Thm_GlobalTheory_CompanionTheory_WaveK_Word_cl_kK
import Theorems.hex_10.hex_57.Thm_GlobalTheory_CompanionTheory_WaveKer_isOpen_GLs
import Theorems.hex_a0.hex_0e.Thm_GlobalTheory_CompanionTheory_WaveKer_val_mem_GLs
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_c2.hex_b7.Thm_GlobalTheory_T_length_function_facts_hold
import Theorems.hex_f9.hex_5c.Thm_PositivityTheory_Rg_BcB_CG_val_mem_GLs
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
namespace PositivityTheory.Rg.BcB.CG.GelP
theorem _root_.solution (M : KMod n)
    {k : Mat n → (M.V →L[ℂ] M.V)} (hk : ContDiffOn ℝ ∞ k (GLs n)) {R : ℝ} (hR : ∀ y ∈ GLs n, R < lg y → k y = 0)
    {F : Mat n → M.V} (hF : ContinuousOn F (GLs n)) : ContDiffOn ℝ ∞ (act μ M k F) (GLs n) := by
  haveI : ProperSpace (Mat n) := inferInstanceAs (ProperSpace (Fin n → Fin n → ℂ))
  have hL := GlobalTheory.T.length_function_facts_hold
  have hCl := GlobalTheory.CompanionTheory.WaveK.Word.cl_kK hL hk hR
  have hG : Good (GLs n) lg (GlobalTheory.CompanionTheory.WaveK.Word.kK k) := ⟨hCl.smooth, hCl.supp⟩
  have hv : Continuous (fun y : G n => (y.val : Mat n)) := Units.continuous_val
  have h := contDiffOn_Iop (Γ := G n) GlobalTheory.CompanionTheory.WaveAll.isOpen_GLs ((hL n).2.2.2.1.continuousOn) μ hv
    val_mem_GLs (hL n).2.2.2.2.1 (hF.comp_continuous hv val_mem_GLs)
    (ContinuousLinearMap.restrictScalarsL ℂ M.V M.V ℝ ℝ) hG
  exact h.congr fun x hx => GlobalTheory.CompanionTheory.WaveK.Word.act_eq_Iop M k F hx
end PositivityTheory.Rg.BcB.CG.GelP
