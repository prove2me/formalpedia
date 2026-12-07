-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.gelOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:00.455863+00:00
-- url     : https://prove2.me/submissions/5e38ffb6-d127-4903-8f8d-e6ac59eb89cb

import Definitions.hex_bf.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousOnFtA
import Definitions.hex_4f.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousOnFtB
import Definitions.hex_85.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_GelOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_be.hex_7f.Thm_PositivityTheory_Rg_BcB_CG_Slice_gelA
import Theorems.hex_ad.hex_f7.Thm_PositivityTheory_Rg_BcB_CG_Slice_gelB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution (hW : WaveEx) (hF : CompatFub) (hTT : TensTest) : GelOf := by
  intro E _ _ _ a b D _ _ _ _ _ _ μa _ μb _ ν _ Ma Mb κ _ ka kb va vb T ψ f c c' v g s m hC hka hkb hψ hg _ hf hc hrep
  refine ⟨fun k' hk0 hk' hrep' i y m₂ x hx => ?_, fun k' hk0 hk' hrep' i y m₁ x hx => ?_⟩
  · exact Slice.gelA hW hF hTT D hC v hka hkb hψ hg hf hc hrep k' hk0 hk' hrep' i y m₂ hx
  · exact Slice.gelB hW hF hTT D hC v hka hkb hψ hg hf hc hrep k' hk0 hk' hrep' i m₁ y hx
end PositivityTheory.Rg.BcB.CG
