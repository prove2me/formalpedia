-- Prove2me | solution 1 for GlobalTheory.CompleteBaseExpansion.gs_eq_of_sval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:47:26.081432+00:00
-- url     : https://prove2.me/submissions/f52db714-8674-4cdc-8ef7-8c291a93e3ae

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
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
theorem _root_.solution (hL : L.IsLB) {φ' : K → (Y' ⟶ X)} (s : LB.Sec (LB.LinComb L φ ε))
    (s' : LB.Sec (LB.LinComb L φ' ε)) (r : Z ⟶ Y) (r' : Z ⟶ Y') (e : ∀ k, r ≫ φ k = r' ≫ φ' k) (z : Z)
    (h : ∀ J, Good L z J → sval s r z J = sval s' r' z J) (j : K → L.ι) (hj : r' z ∈ LB.wchart L φ' j) :
    gs r z (LB.wchart L φ j) (s.f j) = gs r' z (LB.wchart L φ' j) (s'.f j) := by
  obtain ⟨J, hJ⟩ := exists_good_pt hL z
  have hj₀ : r z ∈ LB.wchart L φ j := Set.mem_iInter.2 fun k =>
    (congrArg (fun p : Z ⟶ X => p z ∈ L.U (j k)) (e k)).mpr (Set.mem_iInter.1 hj k)
  refine (sec_trans s r z hj₀ (hJ.mem φ r)).trans (Eq.trans ?_ (sec_trans s' r' z hj (hJ.mem φ' r')).symm)
  refine congrArg₂ (· * ·) (congrArg Units.val (Finset.prod_congr rfl fun k _ => ?_)) (h J hJ)
  beta_reduce
  rw [e k]
end GlobalTheory.CompleteBaseExpansion
