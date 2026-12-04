-- Prove2me | solution 1 for CrystallineSemistableComparison.narrow_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:42.117104+00:00
-- url     : https://prove2.me/submissions/e327ccbb-7a05-419f-b6d8-769f746a6176

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_e2.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_HodgeTateFromSandwich
import Definitions.hex_7a.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Development
import Theorems.hex_25.hex_62.Thm_CrystallineSemistableComparison_t_inv_mem
import Theorems.hex_74.hex_12.Thm_CrystallineSemistableComparison_smooth_of
import Theorems.hex_69.hex_6c.Thm_CrystallineSemistableComparison_bcr_le_bst
import Theorems.hex_60.hex_3b.Thm_CrystallineSemistableComparison_DeRhamComparisonSemistable_dr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst GlobalTheory.LogCris
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution (h1 : PeriodRingFacts) (h2 : BcrisRegularPeriodRing) (h2' : BstRegularPeriodRing) (h3 : ComparisonPairing) (h4 : ComparisonInjectiveStrict) (h5 : ComparisonAdmissible) (h6 : EtaleSideSmoothAndSemistable)
    (hI : ZIn) (hS : SeamS) (hA : SeamAll) : CstNarrow ∧ DeRhamComparisonSemistable := by
  have hd : DeRhamComparisonSemistable := by
    intro l _ K _
    obtain ⟨D, ⟨hL, ⟨e⟩, ⟨β⟩, ⟨κ⟩⟩, -⟩ := hA l K
    obtain ⟨P, -⟩ := h3 l K _ _ D (h1 l K) (h6 hI l K).2 hL e β κ
    exact ⟨P.cmp (h6 hI l K).2 (h4 l K _ _ P (h1 l K) (h6 hI l K).2)⟩
  refine ⟨⟨?_, (smooth_of h1 h2 h3 h4 h5 h6 hI hS).1, hd.dr⟩, hd⟩
  intro l _ K _ M hM n a b
  obtain ⟨D, ⟨hL, ⟨e⟩, ⟨β⟩, ⟨κ⟩⟩, hsp⟩ := hA l K
  obtain ⟨P, hP⟩ := h3 l K _ _ D (h1 l K) (h6 hI l K).2 hL e β κ
  exact h5 l K _ _ P _ (h2' l K) M hM n (h4 l K _ _ P (h1 l K) (h6 hI l K).2 M hM n).1
    (hP _ _ (bcr_le_bst l (t_inv_mem l)) (h2' l K).q_mem hsp M hM hM n) a b
end CrystallineSemistableComparison
