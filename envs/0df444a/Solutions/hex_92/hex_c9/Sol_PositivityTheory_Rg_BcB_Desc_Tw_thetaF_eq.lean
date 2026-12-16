-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.Desc.Tw.thetaF_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:11:24.930104+00:00
-- url     : https://prove2.me/submissions/4cda805a-9ae3-4b70-8e9f-c7d0f2879a95

import Mathlib
import Definitions.hex_dd.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsThetaInvolution
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_83.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_GlobalHarmonicExistence_InvolutionIntegrals_IntegralCompInvol
import Theorems.hex_2e.hex_16.Thm_P2M_PositivityTheory_Rg_BcB_Desc_Tw_map_thetaR__7e0d06f439c6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc GlobalTheory.CompanionTheory.TwY
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.Desc.Tw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.Desc.Tw
theorem _root_.solution (g : GL (Fin n) (Af E)) : thetaF E n g = tF E n g := by
  unfold thetaF finOf tF
  rw [map_thetaR' (pFin E) (conjAd E) (GlobalTheory.ThetaPull.cFin E) GlobalTheory.ThetaPull.pFin_conjAd, pFin_finGL]
  rfl
end PositivityTheory.Rg.BcB.Desc.Tw
