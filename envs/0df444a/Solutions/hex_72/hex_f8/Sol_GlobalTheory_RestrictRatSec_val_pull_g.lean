-- Prove2me | solution 1 for GlobalTheory.RestrictRatSec.val_pull_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:45:17.584581+00:00
-- url     : https://prove2.me/submissions/e117add3-7715-45e2-88d2-9c33fb753811

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_69.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSectionExtension
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
set_option autoImplicit false
open GlobalTheory GlobalTheory.RestrictRatSec
namespace GlobalTheory.RestrictRatSec
theorem _root_.solution {X Y : Scheme.{0}} (B : LB X) (j : Y ⟶ X) (c c' : (B.pull j).ι) :
    ((B.pull j).g c c').val =
      (j.appLE _ _ (inf_le_pull B j c c')).hom (B.g (c PUnit.unit) (c' PUnit.unit)).val := by
  have : (B.pull j).g c c' =
      res (inf_le_pull B j c c') (pullU j _ (B.g (c PUnit.unit) (c' PUnit.unit))) := by
    change ∏ _k : PUnit, _ = _
    exact (Fintype.prod_unique _).trans (zpow_one _)
  rw [this]
  rfl
end GlobalTheory.RestrictRatSec
