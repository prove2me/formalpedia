-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Ell.th_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:14:36.987833+00:00
-- url     : https://prove2.me/submissions/6d274f91-a97d-43a8-a2fb-5a96393405fc

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_64.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousEmbInf
import Definitions.hex_ae.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_EllFormula2J
import Definitions.hex_4e.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IntegrableCut
import Theorems.hex_90.hex_95.Thm_PositivityTheory_Rg_BcB_E1_thetaBasic_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Ell
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.Ell
theorem _root_.solution {δ : H E a b} (hδ : δ ∈ ratH E a b) : E1.th δ ∈ ratH E a b := by
  obtain ⟨γ, rfl⟩ := hδ
  refine ⟨(thetaE E a γ.1, thetaE E b γ.2), ?_⟩
  show (ratGL E a (thetaE E a γ.1), ratGL E b (thetaE E b γ.2)) =
    (thetaA E a (ratGL E a γ.1), thetaA E b (ratGL E b γ.2))
  rw [(E1.thetaBasic_holds E a).2.2 γ.1, (E1.thetaBasic_holds E b).2.2 γ.2]
end PositivityTheory.Rg.BcB.F.Ell
