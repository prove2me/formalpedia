-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.IntMomCombSplit.intMomSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:36.362141+00:00
-- url     : https://prove2.me/submissions/dd7c7eac-87be-4069-abd6-b016b86146e3

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting
namespace GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting
namespace IntMomCombSplit
theorem _root_.solution (h : IntMomCombSplit) : IntMomSplit := by
  intro D cc hc δ hδ B χ hχ p _ hs hp lam
  obtain ⟨h1, h2, Ω, hΩ, h3⟩ := h D cc hc δ hδ B χ hχ p hs hp lam
  exact ⟨h1, h2, Ω, hΩ, fun N N' L L' hA =>
    ⟨(h3 N N' L L' hA).1, (h3 N N' L L' hA).2.1, (h3 N N' L L' hA).2.2.1⟩⟩
end IntMomCombSplit
end GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting
