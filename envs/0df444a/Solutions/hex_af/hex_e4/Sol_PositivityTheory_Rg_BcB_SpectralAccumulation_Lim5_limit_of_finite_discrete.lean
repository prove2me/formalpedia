-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.limit_of_finite_discrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:35:23.069486+00:00
-- url     : https://prove2.me/submissions/5ecaf880-1547-4717-8712-47466d120a55

import Definitions.hex_a4.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_CaseB
import Definitions.hex_51.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_LimitOfFiniteDiscrete
import Theorems.hex_97.hex_94.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_q_all
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ed.hex_ff.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_allLeaves_and
import Theorems.hex_f7.hex_38.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_allLeaves_pos
import Theorems.hex_ee.hex_b5.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_disc_of_pos
import Theorems.hex_a9.hex_41.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_good_of_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
theorem _root_.solution (hFD : FinDisc) (hBT : BlockTypes) (hTB : TwBound) (hNE : NodeEmb) (hG : Graft) (hTS : TwShift)
    (hTr : TrStable) : Lim5 := by
  intro E _ _ _ N W hW
  obtain ⟨Ω, hΩ, h⟩ := q_all hFD hBT hTB hNE hG hTS hTr N W hW
  refine ⟨Ω, hΩ, fun K hK => ?_⟩
  obtain ⟨Θ, hΘ, hS⟩ := h K hK
  refine ⟨Θ, hΘ, ?_⟩
  intro _ _ μ _ R hN hRep V hVd hVt hVb
  obtain ⟨φ, t, t₀, hφ, hp₀, hz₀, hp, hs, hl, htw, he⟩ := hS R hN hRep V hVd hVt hVb
  exact ⟨φ, t, t₀, hφ, good_of_pos hp₀ hz₀, fun k => disc_of_pos (hp k), hs,
    allLeaves_and (allLeaves_pos hp₀) hl, htw, he⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
