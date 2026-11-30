-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.mapU_oC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:31.76042+00:00
-- url     : https://prove2.me/submissions/4dd3f9ef-bf3a-414e-8b36-f61c1ba896fd

import Mathlib
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_d8.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_MapWXi
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
import Theorems.hex_28.hex_96.Thm_CrystallineSemistableComparison_PAlg_oC_theta0
import Theorems.hex_1d.hex_f7.Thm_CrystallineSemistableComparison_PAlg_mapU_th
import Theorems.hex_19.hex_c7.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_surjective_fontaineTheta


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
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
open CrystallineSemistableComparison.PAlg
variable (A B C : PAlg l)
variable {A B C}
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (f : A ⟶ B) (x : OC l) : mapU f (A.oC x) = B.oC x := by
  obtain ⟨y, rfl⟩ := IsPerfectoidField.surjective_fontaineTheta (K := ℂ_[l]) l x
  rw [oC_theta0, oC_theta0, mapU_th, mapW_sW]
end CrystallineSemistableComparison.PAlg
