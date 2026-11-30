-- Prove2me | solution 1 for GlobalTheory.LevelExpansion.exists_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:24:39.222286+00:00
-- url     : https://prove2.me/submissions/e51a3faa-80aa-4a8d-843f-f6892b95af1b

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Theorems.hex_6c.hex_a8.Thm_GlobalTheory_LevelExpansion_trF_act
import Theorems.hex_b5.hex_ff.Thm_P2M_GlobalTheory_LevelExpansion_act___c9a1b15cf001
import Theorems.hex_ff.hex_99.Thm_GlobalTheory_LevelExpansion_le_wchart
import Theorems.hex_fa.hex_ca.Thm_GlobalTheory_LevelExpansion_wchart_le
import Theorems.hex_8a.hex_0c.Thm_GlobalTheory_LinDescent_gs_appLE
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_invariant_functions_descend
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open GlobalTheory.LevelExpansion
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G B : Over S} [GrpObj G] [GrpObj B]
  {q : G ⟶ B} {i : splitTorus S X ⟶ G}
variable {Y : Scheme.{0}} {L : LB Y} {K : Type} [Fintype K] {φ : K → (B.left ⟶ Y)} {ε : K → ℤ}
namespace GlobalTheory.LevelExpansion
theorem _root_.solution [IsMonHom q] [IsMonHom i] [Flat q.left] [Surjective q.left] [QuasiCompact q.left]
    (hi : IsPullback i (toUnit _) q η[B]) (hL : L.IsLB) (s : LB.Sec (LB.LinComb L (fun k => q.left ≫ φ k) ε))
    (hs : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (y : Z ⟶ G) (z : Z.left) (J), Good L z J →
      sval s ((t ≫ i) * y).left z J = sval s y.left z J) :
    ∃ d : LB.Sec (LB.LinComb L φ ε),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good L z J → sval d (r ≫ q.left) z J = sval s r z J := by
  have D := invariant_functions_descend S G B _ q i ‹_› ‹_› ‹_› ‹_› ‹_› hi
  have ex : ∀ j, ∃ a : Γ(B.left, LB.wchart L φ j),
      (q.left.app _).hom a = LinDescent.rs (le_wchart j) (s.f j) := fun j =>
    (D _).2.2 _ fun Z t y h₁ h₂ => fn_ext fun z _ => by
      rw [gs_appLE _ _ ⊤ _ _ z trivial, gs_appLE _ _ ⊤ _ _ z trivial, Category.id_comp, Category.id_comp]
      have m₁ : ((t ≫ i) * y).left z ∈ q.left ⁻¹ᵁ LB.wchart L φ j := h₁ (Set.mem_univ z)
      have m₂ : y.left z ∈ q.left ⁻¹ᵁ LB.wchart L φ j := h₂ (Set.mem_univ z)
      refine (gs_res ((t ≫ i) * y).left z (le_wchart j) m₁ (s.f j)).trans
        (Eq.trans ?_ (gs_res y.left z (le_wchart j) m₂ (s.f j)).symm)
      choose J hJ using fun χ : Z.left ⟶ Y => exists_chart hL (χ z)
      have hJ' : Good L z J := hJ
      refine (sec_trans s ((t ≫ i) * y).left z (le_wchart j m₁) (hJ'.mem _ _)).trans
        (Eq.trans ?_ (sec_trans s y.left z (le_wchart j m₂) (hJ'.mem _ _)).symm)
      refine congrArg₂ (· * ·) ?_ (hs Z t y z J hJ')
      rw [trF_act hi]
      simp only [act_φ hi]
  choose a ha using ex
  have hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) j, r z ∈ q.left ⁻¹ᵁ LB.wchart L φ j →
      gs (r ≫ q.left) z _ (a j) = gs r z (LB.wchart L (fun k => q.left ≫ φ k) j) (s.f j) := fun Z r z j hz => by
    rw [← gs_pull r q.left z _ hz, ha]
    exact gs_res r z _ hz _
  refine ⟨⟨a, fun j j' => (D _).1 (fn_ext fun y hy => ?_)⟩, fun Z r z J hJ => ?_⟩
  · have hm : (𝟙 G.left ≫ q.left) y ∈ LB.wchart L φ j ⊓ LB.wchart L φ j' := hy
    refine (gs_pull (𝟙 _) q.left y _ hm _).trans (Eq.trans ?_ (gs_pull (𝟙 _) q.left y _ hm _).symm)
    refine (gs_res _ y _ hm _).trans (Eq.trans ?_ ((gs_mul _ y _ hm _ _).trans (congrArg₂ (· * ·)
      ((gs_unit _ y _ hm _).trans (congrArg Units.val (gm_linComb L φ ε _ y j j' hm.1 hm.2)))
      (gs_res _ y _ hm _))).symm)
    refine (hv _ (𝟙 _) y j hy.1).trans (Eq.trans ?_ (congrArg _ (hv _ (𝟙 _) y j' hy.2)).symm)
    refine (sec_trans s (𝟙 _) y (le_wchart j hy.1) (le_wchart j' hy.2)).trans ?_
    simp only [trF, Category.assoc]
  · rw [sval_of _ _ z J (fun k => J (r ≫ q.left ≫ φ k)) (fun k => by rw [Category.assoc])]
    exact hv Z r z _ (wchart_le _ (hJ.mem (fun k => q.left ≫ φ k) r))
end GlobalTheory.LevelExpansion
