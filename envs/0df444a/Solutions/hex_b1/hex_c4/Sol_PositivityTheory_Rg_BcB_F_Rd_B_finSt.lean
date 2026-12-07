-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rd.B.finSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:25:53.306682+00:00
-- url     : https://prove2.me/submissions/b6c6bafb-9c69-4226-80f0-c9432b0f3831

import Definitions.hex_5b.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbDefs
import Definitions.hex_ba.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbFin
import Definitions.hex_5e.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GelfandValueContinuity_FinSt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_16.hex_58.Thm_PositivityTheory_Rg_BcB_F_Rd_B_convF_idem
import Theorems.hex_4c.hex_74.Thm_PositivityTheory_Rg_BcB_F_Rd_B_convF_mulF_idem
import Theorems.hex_02.hex_b2.Thm_PositivityTheory_Rg_BcB_F_Rd_B_mulF_idem_rinv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.F.borelG PositivityTheory.Rg.BcB.F.borelF borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd PositivityTheory.Rg.BcB.F.Rd.B
namespace PositivityTheory.Rg.BcB.F.Rd.B
theorem _root_.solution : FinSt := by
  intro E _ _ _ B K₁ K₂ o₁ c₁ o₂ c₂ cK ψ₀ hc hψ
  exact ⟨fun A f hf => ⟨convF_idem B K₁ K₂ o₁ o₂ cK hc ψ₀ hψ f hf,
    fun ψ hψ' => convF_mulF_idem B K₁ K₂ o₁ c₁ o₂ c₂ cK hc ψ₀ hψ ψ hψ' f hf⟩,
    fun ψ _ => mulF_idem_rinv B K₁ K₂ cK ψ₀ hψ ψ⟩
end PositivityTheory.Rg.BcB.F.Rd.B
