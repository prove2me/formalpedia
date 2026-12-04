-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.nontrivial_div_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:58:21.949649+00:00
-- url     : https://prove2.me/submissions/1b9dd795-6636-4717-b080-282e47d4dc02

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_36.hex_9f.Thm_GlobalTheory_AbLaw_lbSheaf_genEquivIso_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_42.hex_8d.Thm_GlobalTheory_LB_SheafModel_coord_independent
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_3b.hex_99.Thm_GlobalTheory_LB_unitHom_app
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.lbSheaf.genEquivIso_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
open Geo.Tor
variable (R : Type) [CommRing R] [IsDomain R]
namespace GlobalTheory.AbLaw.LbSheafModel
theorem _root_.solution :
    Nontrivial (LB.Sec (LB.div (GlobalTheory.ProjSpace.O1 R 1) (Inh.trivLB (PSpace R 1)))) := by
  rw [(lbSheaf.secEquivHom (Inh.trivLB_isLB _) (GlobalTheory.ProjSpace.O1_isLB R 1)).nontrivial_congr]
  refine ⟨(trivIso _).inv ≫ unitHom (ProjSpace.coord R 1 0), (trivIso _).inv ≫ unitHom 0,
    fun h => ?_⟩
  have e := congrArg (fun φ => φ.app ⊤ (1 : Γ(PSpace R 1, ⊤))) ((cancel_epi _).1 h)
  simp only [unitHom_app, one_smul] at e
  have e0 : ofSec (0 : LB.Sec (GlobalTheory.ProjSpace.O1 R 1)) ⊤ = 0 := map_zero (globalEquiv _).symm
  refine one_ne_zero (SheafModel.coord_independent R 1 0 ?_).1
  rw [e, e0]
  simp
end GlobalTheory.AbLaw.LbSheafModel
