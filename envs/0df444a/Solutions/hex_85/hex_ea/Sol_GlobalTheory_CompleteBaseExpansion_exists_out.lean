-- Prove2me | solution 1 for GlobalTheory.CompleteBaseExpansion.exists_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:35:29.998833+00:00
-- url     : https://prove2.me/submissions/ee4e7848-ccef-42ab-a714-e855bdf99e85

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Definitions.hex_c1.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpansionSectionLineBundlePower
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfWeightSum
import Definitions.hex_4b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueExpansionSectionAdmissibleBase
import Theorems.hex_eb.hex_ab.Thm_GlobalTheory_CompleteBaseExpansion_le_pull
import Theorems.hex_38.hex_4b.Thm_GlobalTheory_CompleteBaseExpansion_g_pull
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.CompleteBaseExpansion
open GlobalTheory.BaseExpansionExists
variable {X Y Y' Z : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
namespace GlobalTheory.CompleteBaseExpansion
theorem _root_.solution (h : Y' ⟶ Y) (s' : LB.Sec ((LB.LinComb L φ ε).pull h)) :
    ∃ s : LB.Sec (LB.LinComb L (fun k => h ≫ φ k) ε), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (j : K → L.ι),
      r z ∈ LB.wchart L (fun k => h ≫ φ k) j →
      gs r z (LB.wchart L (fun k => h ≫ φ k) j) (s.f j) =
        gs r z (((LB.LinComb L φ ε).pull h).U (fun _ => j)) (s'.f (fun _ => j)) := by
  refine ⟨⟨fun j => (Y'.presheaf.map (homOfLE (le_pull (ε := ε) h j)).op).hom (s'.f (fun _ => j)),
    fun j j' => fn_ext fun y hy => ?_⟩, fun Z r z j hz => gs_res r z _ hz _⟩
  have hm : (𝟙 Y' : Y' ⟶ Y') y ∈ ((LB.LinComb L φ ε).pull h).U (fun _ => j) ⊓
    ((LB.LinComb L φ ε).pull h).U (fun _ => j') := ⟨le_pull h j hy.1, le_pull h j' hy.2⟩
  refine ((gs_res (𝟙 Y') y _ hy _).trans (gs_res (𝟙 Y') y (le_pull h j) hy.1 _)).trans (Eq.trans ?_
    ((gs_mul (𝟙 Y') y _ hy _ _).trans (congrArg₂ (· * ·) ((gs_unit (𝟙 Y') y _ hy _).trans
      (congrArg Units.val (gm_linComb L _ ε (𝟙 Y') y j j' hy.1 hy.2)))
      ((gs_res (𝟙 Y') y _ hy _).trans (gs_res (𝟙 Y') y (le_pull h j') hy.2 _)))).symm)
  exact (gs_res (𝟙 Y') y _ hm _).symm.trans ((congrArg (gs (𝟙 Y') y _) (s'.compat _ _)).trans
    ((gs_mul (𝟙 Y') y _ hm _ _).trans (congrArg₂ (· * ·) (g_pull h y _ _ hm.1 hm.2) (gs_res (𝟙 Y') y _ hm _))))
end GlobalTheory.CompleteBaseExpansion
