-- Prove2me | solution 1 for GlobalTheory.TrueGeo.InducedPow.pow_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:43:29.775728+00:00
-- url     : https://prove2.me/submissions/5efc61b4-1727-4267-ba84-a55bdd788a84

import Mathlib
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.InducedPow
variable {X Z : Scheme.{0}} (B : LB X) (j : Z ⟶ X) (m : ℕ)
namespace GlobalTheory.TrueGeo.InducedPow
theorem _root_.solution (i i' : (lbPow B m).ι)
    (l : (lbPow B m).U i ⊓ (lbPow B m).U i' ≤ B.U (i PUnit.unit) ⊓ B.U (i' PUnit.unit)) :
    ((lbPow B m).g i i').val =
      (X.presheaf.map (homOfLE l).op).hom (B.g (i PUnit.unit) (i' PUnit.unit)).val ^ m := by
  have : (lbPow B m).g i i' = res l (B.g (i PUnit.unit) (i' PUnit.unit)) ^ m := by
    change ∏ _k : PUnit, _ = _
    refine (Fintype.prod_unique _).trans ((zpow_natCast _ _).trans ?_)
    rfl
  rw [this, Units.val_pow_eq_pow_val]
  rfl
end GlobalTheory.TrueGeo.InducedPow
