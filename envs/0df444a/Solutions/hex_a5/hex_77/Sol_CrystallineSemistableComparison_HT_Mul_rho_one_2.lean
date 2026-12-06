-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.Mul.rho_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:19.188011+00:00
-- url     : https://prove2.me/submissions/c508697d-94f9-488a-99c9-72f746c33c7a

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Definitions.hex_c4.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_PowZeroSmul
import Theorems.hex_29.hex_04.Thm_CrystallineSemistableComparison_HT_Mul_rS_one
import Theorems.hex_47.hex_3d.Thm_CrystallineSemistableComparison_HT_Mul_b_one
import Theorems.hex_40.hex_b9.Thm_CrystallineSemistableComparison_HT_Mul_pow_zero_smul
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb Mul
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K} {m : ℕ} (L : Lv Y m) (M : Model l K)
open CrystallineSemistableComparison.HT.Mul
namespace CrystallineSemistableComparison.HT.Mul
theorem _root_.solution : L.Rho (Y.oneS M) (L.μ M 0 0 0 (oneH M.q)) :=
  ⟨0, oneG (L.QA M), fun n => (rS_one L M n).symm.trans (pow_zero_smul _ _).symm, (pow_zero_smul _ _).trans (b_one L M).symm⟩
end CrystallineSemistableComparison.HT.Mul
