-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.isoBij_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:51:25.827069+00:00
-- url     : https://prove2.me/submissions/7a98ad1d-dbb4-4594-a343-816b4cbb1363

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
import Definitions.hex_18.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_IsoBij
import Theorems.hex_58.hex_6e.Thm_CrystallineSemistableComparison_Onto_IsoBijectionLift_rel_bij
import Theorems.hex_3f.hex_d2.Thm_CrystallineSemistableComparison_Onto_IsoBijectionLift_isEquiv
import Theorems.hex_84.hex_a6.Thm_CrystallineSemistableComparison_Onto_IsoBijectionLift_tau_bij
import Theorems.hex_18.hex_df.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_cosieve
import Theorems.hex_01.hex_4e.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_pull
import Theorems.hex_8b.hex_bc.Thm_CrystallineSemistableComparison_P_adj_mor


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w w'
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open IsoBijectionLift
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : IsoBij := by
  intro K _ Z Y q π U V hiso hV Q Q' hQ hQ' hQQ a h h' n
  have := hiso
  have hb : ∀ n, Function.Bijective ((morU (morG π rfl a) h).pull n) := by
    have : (morU (morG π rfl a) h).G.IsEquivalence :=
      isEquiv π U q V hV (inU q V) (inU (π ≫ q) (π ⁻¹ᵁ V)) (CosieveSiteLaws.inU_cosieve q V) (fun T hT => hT) h
        (fun T hT => (CosieveSiteLaws.inU_pull q π V T).2 hT)
    exact CrystallineSemistableComparison.P.adj_mor _ (fun T => tau_bij π q a T.obj)
  have hc : ∀ n, Function.Bijective ((morU (morG π rfl a) (U := inU q V ⊓ Q) (U' := inU (π ≫ q) (π ⁻¹ᵁ V) ⊓ Q')
      (fun T hT => ⟨h T hT.1, h' T hT.2⟩)).pull n) := by
    have : (morU (morG π rfl a) (U := inU q V ⊓ Q) (U' := inU (π ≫ q) (π ⁻¹ᵁ V) ⊓ Q')
        (fun T hT => ⟨h T hT.1, h' T hT.2⟩)).G.IsEquivalence :=
      isEquiv π U q V hV (inU q V ⊓ Q) (inU (π ≫ q) (π ⁻¹ᵁ V) ⊓ Q')
        (fun T T' f hT => ⟨CosieveSiteLaws.inU_cosieve q V f hT.1, hQ f hT.2⟩) (fun T hT => hT.1)
        (fun T hT => ⟨h T hT.1, h' T hT.2⟩)
        (fun T hT => ⟨(CosieveSiteLaws.inU_pull q π V T).2 hT.1, hQQ T hT.2⟩)
    exact CrystallineSemistableComparison.P.adj_mor _ (fun T => tau_bij π q a T.obj)
  exact rel_bij (morG π rfl a) hQ hQ' h h' hb hc n
end CrystallineSemistableComparison.Onto
