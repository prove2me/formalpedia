-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.pTest_logSize_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:22:38.009686+00:00
-- url     : https://prove2.me/submissions/87632813-6cac-4447-9262-d25f7c4ce260

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Definitions.hex_11.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestVeryCuspMulConst
import Theorems.hex_0a.hex_03.Thm_PositivityTheory_Rg_BcB_CG_pTest_logSizeM_le
import Theorems.hex_eb.hex_2e.Thm_PositivityTheory_Rg_BcB_CG_pTest_inf_le
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution (x : GA E n) {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, lg (gInf v x).val ≤ R) :
    logSize x ≤ 2 * Fintype.card (InfinitePlace E) * R + logSize (finGL E n (gFin x)) := by
  have h1 := pTest_logSizeM_le x
  have h2 := pTest_logSizeM_le x⁻¹
  have h3 := pTest_inf_le x hR h
  rw [map_inv, map_inv] at h2
  unfold logSize
  linarith [h3.1, h3.2]
end PositivityTheory.Rg.BcB.CG
