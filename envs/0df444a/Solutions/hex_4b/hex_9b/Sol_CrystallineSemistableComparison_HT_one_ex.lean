-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.one_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T23:43:45.710076+00:00
-- url     : https://prove2.me/submissions/18354ee6-08de-4ae4-b7a7-7c22cd9c721c

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
import Theorems.hex_ce.hex_b4.Thm_CrystallineSemistableComparison_HT_nz
import Theorems.hex_9d.hex_95.Thm_CrystallineSemistableComparison_HT_inv_gb
import Theorems.hex_22.hex_d8.Thm_CrystallineSemistableComparison_E_etIn
import Theorems.hex_a6.hex_30.Thm_GlobalTheory_EtC_RedCoef_a11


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
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH GlobalTheory.EtC E E.Main
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (r : Roots l) (M : Model l K) : ∃ v : M.T 0, ∀ k, v.lev k = one (l ^ k) M.spc :=
  ⟨(⟨fun k => one (l ^ k) (sch.obj (gb M)), fun k =>
      haveI := nz (l := l) (k + 1)
      ((etIn.a11 (l ^ (k + 1)) (l ^ k) (pow_dvd_pow l k.le_succ) _).2.1 (inv_gb r M (k + 1))).1⟩ :
    Hl l (sch.obj (gb M)) ((0 : ℕ) : ℤ) 0), fun _ => rfl⟩
end CrystallineSemistableComparison.HT
