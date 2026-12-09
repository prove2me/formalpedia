-- Prove2me | solution 1 for DiscreteGroups.T1.G.domOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:40.798109+00:00
-- url     : https://prove2.me/submissions/4672e67c-4da9-44dd-a0b0-bfdc095434c2

import Definitions.hex_a8.hex_2b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UncutHalf
import Definitions.hex_c9.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_AdmissibleLeHolds
import Definitions.hex_44.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFundamentalDomainRangeProdMap
import Definitions.hex_d3.hex_a8.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_DomOneMeasure
import Theorems.hex_fe.hex_f1.Thm_DiscreteGroups_T1_G_domOne_measure
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9e.hex_ff.Thm_GlobalTheory_CompanionTheory_PairDom_isFundamentalDomain_range_prodMap
import Theorems.hex_24.hex_53.Thm_GlobalTheory_CompanionTheory_PairDom_isMulRightInvariant_GA
import Theorems.hex_66.hex_64.Thm_PositivityTheory_Rg_BcB_E1_domEx_holds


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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.E1
open scoped Classical
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
namespace DiscreteGroups.T1.G
theorem _root_.solution : DomOne := by
  intro E _ _ _ n _ _ _ _ μ₁ _ μ₂ _
  obtain ⟨F₁, h₁⟩ := domEx_holds E n μ₁
  obtain ⟨F₂, h₂⟩ := domEx_holds E 0 μ₂
  have := CuspidalL2GL.locallyCompactSpace_GA E n
  have := CuspidalL2GL.locallyCompactSpace_GA E 0
  have := CuspidalL2GL.secondCountableTopology_GA E n
  have := CuspidalL2GL.secondCountableTopology_GA E 0
  have := GlobalTheory.CompanionTheory.PairDom.isMulRightInvariant_GA E n μ₁
  have := GlobalTheory.CompanionTheory.PairDom.isMulRightInvariant_GA E 0 μ₂
  have : SigmaFinite μ₁ := sigmaFinite_of_locallyFinite
  have : SigmaFinite μ₂ := sigmaFinite_of_locallyFinite
  obtain ⟨μ, hh, hf, hi, hc⟩ := domOne_measure μ₁ μ₂ (ratH E n 0) (F₁ ×ˢ F₂)
    (GlobalTheory.CompanionTheory.PairDom.isFundamentalDomain_range_prodMap μ₁ μ₂ (ratGL E n) (ratGL E 0) F₁ F₂ h₁ h₂) (borelH E n 0)
    Prod.borelSpace.measurable_eq
  exact ⟨F₁, F₂, ⟨μ, hh, F₁ ×ˢ F₂, hf⟩, h₁, h₂, fun τ φ => hi _, fun F hF hs => hc F hF hs⟩
end DiscreteGroups.T1.G
