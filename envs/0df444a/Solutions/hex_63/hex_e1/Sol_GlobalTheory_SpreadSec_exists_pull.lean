-- Prove2me | solution 1 for GlobalTheory.SpreadSec.exists_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:21:42.035456+00:00
-- url     : https://prove2.me/submissions/5dae124b-9a51-4514-976f-9e5490b391b7

import Mathlib
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_43.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZeroOfIsAffineOpen
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNeZeroClosedFibre
import Theorems.hex_46.hex_34.Thm_GlobalTheory_FlatSec_gs_sec_trans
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SpreadSec
variable {X X' : Scheme.{0}}
namespace GlobalTheory.SpreadSec
theorem _root_.solution {M : LB X} (s : LB.Sec M) (π : X' ⟶ X) :
    ∃ t : LB.Sec (M.pull π), ∀ (j : (M.pull π).ι) (z : X'), π z ∈ M.U (j PUnit.unit) →
      gs (𝟙 X') z _ (t.f j) = gs π z _ (s.f (j PUnit.unit)) := by
  let a : ∀ j : (M.pull π).ι, Γ(X', (M.pull π).U j) := fun j =>
    rs X' (LB.wchart_le M (fun _ : PUnit => π) j PUnit.unit) ((π.app _).hom (s.f (j PUnit.unit)))
  have ha : ∀ (j : (M.pull π).ι) (z : X'), π z ∈ M.U (j PUnit.unit) →
      gs (𝟙 X') z _ (a j) = gs π z _ (s.f (j PUnit.unit)) := fun j z hz => by
    have hm : (𝟙 X' : X' ⟶ X') z ∈ (M.pull π).U j := Set.mem_iInter.2 fun _ => hz
    refine (gs_res (𝟙 X') z _ hm _).trans ?_
    rw [gs_pull (𝟙 X') π z _ hz, Category.id_comp]
  refine ⟨⟨a, fun i j => fn_ext fun z hz => ?_⟩, ha⟩
  have hi : π z ∈ M.U (i PUnit.unit) := Set.mem_iInter.1 hz.1 PUnit.unit
  have hj : π z ∈ M.U (j PUnit.unit) := Set.mem_iInter.1 hz.2 PUnit.unit
  refine ((gs_res (𝟙 X') z _ hz _).trans (ha i z hi)).trans (Eq.trans ?_ ((gs_mul (𝟙 X') z _ hz _ _).trans
    (congrArg₂ (· * ·) ((gs_unit (𝟙 X') z _ hz _).trans
      (congrArg Units.val (gm_linComb M _ _ (𝟙 X') z i j hz.1 hz.2))) ((gs_res (𝟙 X') z _ hz _).trans
        (ha j z hj)))).symm)
  rw [FlatSec.gs_sec_trans s π z hi hj, Fintype.prod_unique, zpow_one, Category.id_comp]
end GlobalTheory.SpreadSec
