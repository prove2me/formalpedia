-- Prove2me | solution 1 for GlobalTheory.TrueGeo.Res.valAt_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:47:27.670058+00:00
-- url     : https://prove2.me/submissions/dca027f7-15c5-4615-a078-80f8d373b5eb

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Theorems.hex_6f.hex_b9.Thm_GlobalTheory_TrueGeo_Res_valAt_fnOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TopForm Formalism.BasicNotions
open scoped ComplexOrder
open GlobalTheory GlobalTheory.TrueGeo
open GlobalTheory.TrueGeo.Res
variable {K K' : Type} [Field K] [Field K'] {Z : Scheme.{0}} [IsIntegral Z] (y : Sp K ⟶ Z) {f g : Z.functionField}
variable {y}
variable (y)
namespace GlobalTheory.TrueGeo.Res
theorem _root_.solution {k : Type} [Field k] {Y : Var k} {y : Sp K ⟶ Y.X} {φ : k →+* K} (h : y ≫ Y.str = spMap φ) (a : k) :
    valAt y (algebraMap k Y.Fn a) = φ a := by
  rw [IsScalarTower.algebraMap_apply k Γ(Y.X, ⊤) Y.Fn]
  refine (valAt_fnOf (U := ⊤) trivial trivial _).trans ?_
  have e := congrArg (fun q => q.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))
  have e' : (y.appTop).hom (algebraMap k Γ(Y.X, ⊤) a) = (Scheme.ΓSpecIso (.of K)).inv.hom (φ a) := by
    refine Eq.trans ?_ e.symm
    change ((y ≫ Y.str).appTop).hom _ = ((spMap φ).appTop).hom _
    rw [h]
  refine Eq.trans (congrArg (Scheme.ΓSpecIso (.of K)).hom.hom (Eq.trans ?_ e')) (Iso.inv_hom_id_apply _ _)
  exact congrArg (fun q => q.hom (algebraMap k Γ(Y.X, ⊤) a)) (Scheme.Hom.appLE_eq_app y (U := ⊤))
end GlobalTheory.TrueGeo.Res
