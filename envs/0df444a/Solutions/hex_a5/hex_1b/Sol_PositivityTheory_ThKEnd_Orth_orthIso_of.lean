-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Orth.orthIso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:58.749923+00:00
-- url     : https://prove2.me/submissions/d9053be1-1025-46c0-ab3c-532c0e11b848

import Definitions.hex_e2.hex_c9.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_HodgeTateFromSandwich
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_85.hex_24.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsFull
import Definitions.hex_14.hex_8e.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_SigThConstOf
import Theorems.hex_29.hex_22.Thm_PositivityTheory_ThKEnd_Orth_chrW_inv_ne
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_dd.hex_ea.Thm_PositivityTheory_ThKEst_dom_of_domSoU
import Theorems.hex_7f.hex_b1.Thm_PositivityTheory_ThKEst_dom_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst
namespace PositivityTheory.ThKEnd.Orth
theorem _root_.solution (hB : ThetaBasic) (hP : TriplePair) (hW : WeilConv) (hD : DomSoU) (hF : SoFin) (hS : PolSch) (hN : GoodNe)
    (h1 : SigRapid) (h2 : SigThConst) (h3 : ThZero) (h4 : ThPerp) : OrthIso := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT f hf hc
  obtain ⟨p, p', w⟩ := hP F E σ B a a' G X om om' hT
  have hr := h1 F E σ B a a' G X om om' hT f hf hc
  have hk := h2 F E σ B a a' G X om om' hT f hf hr
  have hn := (hN F E σ B a a' G X om om' hT _ hT.chars.good).2
  have e1 := hT.geo.aBig
  have e2 := hT.geo.lt
  have e3 := hT.geo.eBig
  refine ⟨fun hp Φ hΦ => ?_, fun hq Φ hΦ => ?_⟩
  · have s := hS F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p Φ hΦ
    obtain ⟨c1, c2⟩ := (hW F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p (Or.inl w)).1 Φ s
    exact h4 F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p f hr Φ s c1 c2 fun μ D hμ hD =>
      h3 F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p (by omega) hp (by omega) (by omega)
        (fun t e => chrW_inv_ne (hn t) (by rw [e]; rfl)) μ D hμ hD f hr (hk μ D hμ hD).1 Φ s
  · have s := hS F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p' Φ hΦ.1
    obtain ⟨m, f₀, φ, hφ, rfl⟩ := (hF F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p').1 Φ hΦ.2
    obtain ⟨c1, c2, -⟩ := dom_sum hB p' (dom_of_domSoU hD p') f₀ φ hφ fun i => (hφ i).1
    exact h4 F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p' f hr _ s c1 c2 fun μ D hμ hD =>
      h3 F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p' hq (by omega) (by omega) (by omega)
        (fun t e => hn t (by rw [Chars.ν, e]; rfl)) μ D hμ hD f hr (hk μ D hμ hD).2 _ s
end PositivityTheory.ThKEnd.Orth
