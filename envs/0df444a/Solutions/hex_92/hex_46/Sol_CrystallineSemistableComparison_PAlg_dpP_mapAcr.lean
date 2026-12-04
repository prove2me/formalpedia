-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.dpP_mapAcr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:13:08.71508+00:00
-- url     : https://prove2.me/submissions/5c1a6ba3-1df8-4fad-bc13-feb4c75279df

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Theorems.hex_f4.hex_dc.Thm_CrystallineSemistableComparison_PAlg_isPd_pdPFil
import Theorems.hex_2b.hex_5e.Thm_CrystallineSemistableComparison_PAlg_mkAcr_surjective
import Theorems.hex_ed.hex_28.Thm_CrystallineSemistableComparison_PAlg_PdOk_acris_positive_filtration
import Theorems.hex_e6.hex_90.Thm_CrystallineSemistableComparison_PAlg_twist_acrisZero_preserves_filtration
import Theorems.hex_0e.hex_26.Thm_CrystallineSemistableComparison_RL_pd_mor
import Theorems.hex_14.hex_ef.Thm_CrystallineSemistableComparison_RL_pdi
import Theorems.hex_7e.hex_2f.Thm_GlobalTheory_CompanionTheory_PerfFil_GradedFiltration_mkAcr_surjective
import Theorems.hex_cc.hex_5e.Thm_GlobalTheory_CompanionTheory_TwFil_twist_acrisZero_preserves_filtration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (A : PAlg l)
variable {A} {B : PAlg l}
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (f : A ⟶ B) (n : ℕ) : DividedPowers.IsDPMorphism (A.pdPFil n) (B.pdPFil n) (mapAcr f n) :=
  RL.pd_mor _ _ _ _ _ _ (pdOk_hom f).acr0 _ (A.mkAcr_surjective n) (RL.pdi A).2.1 (A.isPd_pdPFil n) (B.isPd_pdPFil n)
    ((pdOk_hom f).acris_positive_filtration fun x hx => Ideal.mem_sup_right (twist_acrisZero_preserves_filtration f 1 x hx)) fun _ => rfl
end CrystallineSemistableComparison.PAlg
