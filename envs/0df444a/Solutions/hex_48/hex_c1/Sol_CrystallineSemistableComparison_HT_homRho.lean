-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.homRho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:47:02.397733+00:00
-- url     : https://prove2.me/submissions/bc0efedf-8389-44fa-9295-7ae8dbf189d8

import Mathlib
import Definitions.hex_58.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmulMorPull
import Definitions.hex_a5.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_NmAMem
import Theorems.hex_f0.hex_13.Thm_CrystallineSemistableComparison_HT_HomP_red_sq
import Theorems.hex_01.hex_32.Thm_CrystallineSemistableComparison_HT_HomP_b_sq
import Theorems.hex_1b.hex_74.Thm_CrystallineSemistableComparison_HT_HomP_r_sq
import Theorems.hex_38.hex_3a.Thm_CrystallineSemistableComparison_HT_HomP_step
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution : HomRho l K := fun h _ _ u hu mm hpt r j x w hw => hw.elim fun e he => he.elim fun z hz =>
  ⟨e, (HomP.mZ h u hu r).pull j z,
    fun n => HomP.step ((HomP.mZn h u hu r n).pull j) l e (hz.1 n) (HomP.red_sq h u hu r n j z)
      (HomP.r_sq h u hu (mm n) (hpt n) r j (x n)),
    (HomP.step (h.fW u hu r j) l e hz.2.symm (HomP.b_sq h u hu r j z) rfl).symm⟩
end CrystallineSemistableComparison.HT
