-- Prove2me | solution 1 for GlobalTheory.LevelExpansion.glue_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:42:04.117223+00:00
-- url     : https://prove2.me/submissions/a46ade7f-7be2-4aac-9f97-c976b8331bbb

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
import Theorems.hex_0f.hex_a7.Thm_GlobalTheory_LinDescent_glue_sec
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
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
theorem _root_.solution {W : Scheme.{0}} (hL : L.IsLB) (ψ : K → (W ⟶ Y)) (ε : K → ℤ) {κ : Type} (O : κ → W.Opens)
    (c : κ → K → L.ι) (hc : ∀ k, O k ≤ LB.wchart L ψ (c k)) (cov : ∀ x, ∃ k, x ∈ O k) (b : ∀ k, Γ(W, O k))
    (h : ∀ k l x, x ∈ O k → x ∈ O l →
      gs (𝟙 W) x (O k) (b k) = (trF ψ ε (𝟙 W) x (c k) (c l)).val * gs (𝟙 W) x (O l) (b l)) :
    ∃ τ : LB.Sec (LB.LinComb L ψ ε), ∀ (Z : Scheme.{0}) (r : Z ⟶ W) (z : Z) j k, r z ∈ LB.wchart L ψ j → r z ∈ O k →
      gs r z (LB.wchart L ψ j) (τ.f j) = (trF ψ ε r z j (c k)).val * gs r z (O k) (b k) := by
  obtain ⟨m, hm, hm'⟩ := LinDescent.glue_sec (DVR.linComb_isLB _ hL ψ ε) ⊤ O c (fun _ => le_top) hc
    (fun x _ => cov x) b (fun k l x hk hl => (h k l x hk hl).trans
      (congrArg (fun u : (W.presheaf.stalk x)ˣ => u.val * _) (gm_linComb L ψ ε (𝟙 W) x _ _ (hc k hk) (hc l hl)).symm))
  have le : ∀ j, (LB.LinComb L ψ ε).U j ≤ ⊤ ⊓ (LB.LinComb L ψ ε).U j := fun j => le_inf le_top le_rfl
  refine ⟨⟨fun j => LinDescent.rs (le j) (m j), fun j j' => fn_ext fun y hy => ?_⟩, fun Z r z j k hj hk => ?_⟩
  · refine ((gs_res (𝟙 W) y _ hy _).trans (gs_res (𝟙 W) y (le j) hy.1 _)).trans (Eq.trans ?_
      ((gs_mul (𝟙 W) y _ hy _ _).trans (congrArg₂ (· * ·) (gs_unit (𝟙 W) y _ hy _)
        ((gs_res (𝟙 W) y _ hy _).trans (gs_res (𝟙 W) y (le j') hy.2 _)))).symm)
    exact hm W (𝟙 W) y j j' trivial hy.1 hy.2
  · exact (gs_res r z (le j) hj _).trans ((hm' Z r z j k hj hk).trans
      (congrArg (fun u : (Z.presheaf.stalk z)ˣ => u.val * _) (gm_linComb L ψ ε r z _ _ hj (hc k hk))))
end GlobalTheory.LevelExpansion
