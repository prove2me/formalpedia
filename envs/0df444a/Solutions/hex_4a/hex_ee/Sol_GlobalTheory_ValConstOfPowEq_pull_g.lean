-- Prove2me | solution 1 for GlobalTheory.ValConstOfPowEq.pull_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:50:51.661221+00:00
-- url     : https://prove2.me/submissions/f190e743-9c2c-4b61-9679-ac5feebd59cb

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_9a.hex_54.Thm_GlobalTheory_ValConstOfPowEq_prod_punit
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.ValConstOfPowEq
theorem _root_.solution (L : LB X) (q : Y ⟶ X) (i j : PUnit → L.ι) :
    (L.pull q).g i j = res (le_inf (inf_le_left.trans (LB.wchart_le L (fun _ => q) i PUnit.unit))
      (inf_le_right.trans (LB.wchart_le L (fun _ => q) j PUnit.unit)))
      (pullU q _ (L.g (i PUnit.unit) (j PUnit.unit))) :=
  prod_punit _
end GlobalTheory.ValConstOfPowEq
