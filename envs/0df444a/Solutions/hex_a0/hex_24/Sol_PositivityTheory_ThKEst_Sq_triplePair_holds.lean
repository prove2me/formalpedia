-- Prove2me | solution 1 for PositivityTheory.ThKEst.Sq.triplePair_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:15:17.304478+00:00
-- url     : https://prove2.me/submissions/67a7b8eb-277a-4466-889e-bd8f4e63456b

import Definitions.hex_32.hex_7c.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableOfLatticeTorus
import Definitions.hex_10.hex_ef.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_TriplePairHolds
import Theorems.hex_dd.hex_ac.Thm_PositivityTheory_ThKEst_Sq_hecke_div
import Theorems.hex_ef.hex_7f.Thm_PositivityTheory_ThKEst_Sq_res_div
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKEst.Sq
theorem _root_.solution : TriplePair := by
  intro F E _ _ _ _ _ σ B a a' G X om om' h
  have g := h.geo.eBig
  exact ⟨⟨h.base, h.geo.hV, h.geo.hW, h.geo.hM, h.chars.heckeβ, hecke_div h.chars.heckeβ h.chars.heckeα, h.chars.resβ,
      res_div h.chars.resβ h.chars.resα h.geo.even h.geo.even, h.weil⟩,
    ⟨h.base, h.geo.hV', h.geo.hW, h.geo.hM', h.chars.heckeα, hecke_div h.chars.heckeα h.chars.heckeβ, h.chars.resα,
      res_div h.chars.resα h.chars.resβ (add_comm a a' ▸ h.geo.even) h.geo.even, h.weil'⟩, by omega⟩
end PositivityTheory.ThKEst.Sq
