-- Prove2me | solution 1 for GlobalTheory.CoordCompare.exists_gen_of_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:40:37.700353+00:00
-- url     : https://prove2.me/submissions/4fab33ed-cc66-4d52-9242-c746da59e170

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_71.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsGenOfInvariant
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_6c.hex_c7.Thm_GlobalTheory_FunDescent_app_injective
import Theorems.hex_92.hex_bb.Thm_GlobalTheory_FunDescent_exists_app_eq
import Theorems.hex_c7.hex_67.Thm_GlobalTheory_FunDescent_isUnit_of_isUnit_app
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CoordCompare
namespace GlobalTheory.CoordCompare
theorem _root_.solution {X Y Y' : Scheme.{0}} {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K]
    (φ : K → (Y ⟶ X)) (ε : K → ℤ) (m : Y' ⟶ Y) [Flat m] [Surjective m] [QuasiCompact m]
    (u : LB.Gen (LB.LinComb L (fun k => m ≫ φ k) ε)) (hu : u.IsGen)
    (hinv : ∀ (Z : Scheme.{0}) (r r' : Z ⟶ Y') (z : Z) (J), Good L z J → r ≫ m = r' ≫ m →
      val u r z J = val u r' z J) :
    ∃ v : LB.Gen (LB.LinComb L φ ε), v.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (J), Good L z J → val v (r ≫ m) z J = val u r z J := by
  have hinj := FunDescent.app_injective m
  have le : ∀ j : K → L.ι, m ⁻¹ᵁ LB.wchart L φ j ≤ LB.wchart L (fun k => m ≫ φ k) j :=
    fun j y hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k
  have hex : ∀ j : K → L.ι, ∃ b : Γ(Y, LB.wchart L φ j)ˣ, pullU m _ b = res (le j) (u.s j) := by
    intro j
    obtain ⟨a, ha⟩ := FunDescent.exists_app_eq m (LB.wchart L φ j) (res (le j) (u.s j)).val (by
      intro Z g₁ g₂ h₁ h₂ e
      refine congrArg Units.val (show res h₁ (pullU g₁ _ (res (le j) (u.s j))) =
        res h₂ (pullU g₂ _ (res (le j) (u.s j))) from unit_ext fun y hy => ?_)
      choose J hJ using fun χ : Z ⟶ X => exists_chart hL (χ y)
      have hJ' : Good L y J := hJ
      have key : ∀ (g : Z ⟶ Y') (h : ⊤ ≤ g ⁻¹ᵁ (m ⁻¹ᵁ LB.wchart L φ j)),
          gm (𝟙 Z) y ⊤ (res h (pullU g _ (res (le j) (u.s j)))) =
            (∏ k, gm ((g ≫ m) ≫ φ k) y (L.U (j k) ⊓ L.U (J ((g ≫ m) ≫ φ k)))
              (L.g (j k) (J ((g ≫ m) ≫ φ k))) ^ ε k) * val u g y J := fun g h => by
        refine (gm_res (𝟙 Z) y h hy _).trans ((gm_pull (𝟙 Z) g y _ (h hy) _).trans ?_)
        rw [Category.id_comp]
        refine (gm_res g y (le j) (h hy) _).trans
          ((gen_trans hu g y (le j (h hy)) (hJ'.mem _ _)).trans ?_)
        simp only [trF, Category.assoc]
        rfl
      rw [key, key, e, hinv Z g₁ g₂ y J hJ' e])
    have hua : IsUnit a := FunDescent.isUnit_of_isUnit_app m _ a (ha ▸ Units.isUnit _)
    exact ⟨hua.unit, Units.ext ha⟩
  choose b hb using hex
  have vb : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (j : K → L.ι), r z ∈ m ⁻¹ᵁ LB.wchart L φ j →
      gm (r ≫ m) z _ (b j) = gm r z _ (u.s j) := fun Z r z j hj =>
    (gm_pull r m z _ hj _).symm.trans ((congrArg _ (hb j)).trans (gm_res r z (le j) hj _))
  refine ⟨⟨b⟩, fun i j => Units.ext (hinj _ (congrArg Units.val
    (show pullU m _ _ = pullU m _ _ from unit_ext fun y hy => ?_))), fun Z r z J hJ => ?_⟩
  · refine (gm_pull (𝟙 Y') m y _ hy _).trans (Eq.trans ?_ (gm_pull (𝟙 Y') m y _ hy _).symm)
    refine ((gm_res _ y _ hy _).trans (vb _ (𝟙 Y') y i hy.1)).trans
      ((gen_trans hu (𝟙 Y') y (le i hy.1) (le j hy.2)).trans (Eq.symm ?_))
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·)
      ((gm_linComb L φ ε (𝟙 Y' ≫ m) y i j hy.1 hy.2).trans ?_)
      ((gm_res _ y _ hy _).trans (vb _ (𝟙 Y') y j hy.2)))
    simp only [trF, Category.assoc]
  · rw [val_of u r z J (fun k => J ((r ≫ m) ≫ φ k)) (fun k => by rw [Category.assoc])]
    exact vb Z r z _ (hJ.mem φ (r ≫ m))
end GlobalTheory.CoordCompare
