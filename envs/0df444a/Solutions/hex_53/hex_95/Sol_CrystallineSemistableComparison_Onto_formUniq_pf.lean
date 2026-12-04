-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.formUniq_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:54:14.834411+00:00
-- url     : https://prove2.me/submissions/765bbcb3-443d-4073-aec4-7c7704730f50

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
import Theorems.hex_f8.hex_dd.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_isForm_clsL
import Theorems.hex_e7.hex_53.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_form_uniq
import Theorems.hex_6c.hex_3a.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_lifts_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open FormUniqueness
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : FormUniq := by
  intro K _ Z q V
  refine ⟨OmegaRestriction.lifts_nonempty q V, fun a g₀ g => ?_⟩
  obtain ⟨Λ₀⟩ := OmegaRestriction.lifts_nonempty q V
  exact ⟨clsL q V Λ₀ g₀ g, isForm_clsL Λ₀ g₀ g, fun c hc => OmegaRestriction.form_uniq q hc (isForm_clsL Λ₀ g₀ g)⟩
end CrystallineSemistableComparison.Onto
