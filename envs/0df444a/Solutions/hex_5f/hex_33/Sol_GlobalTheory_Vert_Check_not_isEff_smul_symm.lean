-- Prove2me | solution 1 for GlobalTheory.Vert.Check.not_isEff_smul_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:19:08.181076+00:00
-- url     : https://prove2.me/submissions/98ac4753-70c4-40e5-a6e4-ba67bb371cb9

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_a6.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CapDegUniformiserLine
import Theorems.hex_da.hex_26.Thm_GlobalTheory_Vert_Check_not_isEff_neg_div
import Theorems.hex_07.hex_06.Thm_GlobalTheory_Vert_Check_cls_div_symm
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_56.hex_d4.Thm_GlobalTheory_Vert_Model_GenIso_cls_div_of_smul
import Theorems.hex_26.hex_13.Thm_GlobalTheory_Vert_VertDiv_Extends_smul
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.VB (IsVB)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Check
open Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : Model O}
namespace GlobalTheory.Vert.Check
theorem _root_.solution {E : Z.X.Modules} (hE : IsVB E 1) {g : O} (hg : g ≠ 0)
    (hm : g ∈ maximalIdeal O) : ¬ IsEff (GenIso.div (GenIso.smul E g hg).symm hE hE).cls := by
  rw [cls_div_symm, GenIso.cls_div_of_smul hE hg rfl, one_nsmul]
  exact not_isEff_neg_div hg hm
end GlobalTheory.Vert.Check
