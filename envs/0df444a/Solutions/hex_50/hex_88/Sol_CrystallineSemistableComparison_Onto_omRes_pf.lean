-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.omRes_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:27:30.067807+00:00
-- url     : https://prove2.me/submissions/28921efa-2b04-41e5-a579-648cbc16453d

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_b8.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLawsStatement
import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Theorems.hex_dd.hex_c1.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_isForm_res
import Theorems.hex_46.hex_64.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_isOm_res
import Theorems.hex_2a.hex_c6.Thm_GlobalTheory_T_onto_form_laws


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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : OmRes := by
  intro K _ Z q V V' h k
  exact ⟨OmegaRestriction.phi q h, fun g => rfl, fun a g₀ g c hc => OmegaRestriction.isForm_res q h k g₀ g c hc,
    fun a e e' he he' ω => OmegaRestriction.isOm_res q h k GlobalTheory.T.onto_form_laws a e e' he he' ω⟩
end CrystallineSemistableComparison.Onto
