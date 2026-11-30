-- Prove2me | solution 1 for GlobalTheory.SepPoints.associated_of_isValueAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:24.504708+00:00
-- url     : https://prove2.me/submissions/72317f93-678c-4aa0-b348-449865f83e84

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SepPoints
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : LB G.left}
variable {B : Over S} (θ : LB.Sec (LB.LinComb L (fun _ : Fin 1 => (snd B G).left) (fun _ => 1)))
namespace GlobalTheory.SepPoints
theorem _root_.solution {n : ℤ} {T : Over S} (s : LB.Sec (LPow G L n T)) (w : T ⟶ G)
    (τ : LB.Gen (LB.LinComb L (Y := T.left) (K := Fin 1) (fun _ => w.left) (fun _ => n)))
    (c : Γ(T.left, ⊤)) (h : IsValueAt G L n s w τ c) (z : T.left) (J) (hJ : Good L z J) :
    Associated (sval (φ := fun _ : Fin 1 => (snd T G).left) (ε := fun _ => n) s (ptSecT G w).left z J)
      (gs (𝟙 T.left) z ⊤ c) := by
  have e : (ptSecT G w).left ≫ (snd T G).left = w.left := by rw [← Over.comp_left, ptSecT, lift_snd]
  let j : Fin 1 → L.ι := fun _ => J ((ptSecT G w).left ≫ (snd T G).left)
  have hz : z ∈ LB.wchart L (fun _ : Fin 1 => w.left) j := Set.mem_iInter.2 fun _ => by
    have := hJ ((ptSecT G w).left ≫ (snd T G).left)
    exact (congrArg (fun q => q z ∈ L.U (j 0)) e).mp this
  have e₁ := ((gs_res (𝟙 _) z _ hz _).trans (gs_pull (𝟙 _) (ptSecT G w).left z _
    (val_le G L w j hz) _)).symm.trans ((congrArg (gs (𝟙 T.left) z _) (h j)).trans
      ((gs_mul (𝟙 _) z _ hz _ _).trans
        (congrArg₂ (· * ·) (gs_res (𝟙 _) z le_top hz c) (gs_unit (𝟙 _) z _ hz _))))
  rw [Category.id_comp] at e₁
  exact (Associated.of_eq e₁).trans (associated_mul_unit_left _ _ (Units.isUnit _))
end GlobalTheory.SepPoints
