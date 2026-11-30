-- Prove2me | solution 1 for GlobalTheory.LamCalc.exists_gen_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:10:42.079132+00:00
-- url     : https://prove2.me/submissions/7dfe9b1d-3aab-486a-b33f-d47c08c4b84a

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.LamCalc
open GlobalTheory.PrimNorm
variable {X X' Y : Scheme.{0}}
namespace GlobalTheory.LamCalc
theorem _root_.solution {C A B : LB Y} (a : C.ι → A.ι) (b : C.ι → B.ι) (la : ∀ i, C.U i ≤ A.U (a i))
    (lb : ∀ i, C.U i ≤ B.U (b i))
    (hg : ∀ (y : Y) i j, y ∈ C.U i → y ∈ C.U j → gm (𝟙 Y) y (C.U i ⊓ C.U j) (C.g i j) =
      gm (𝟙 Y) y (A.U (a i) ⊓ A.U (a j)) (A.g (a i) (a j)) * gm (𝟙 Y) y (B.U (b i) ⊓ B.U (b j)) (B.g (b i) (b j)))
    (s : LB.Gen A) (hs : s.IsGen) (t : LB.Gen B) (ht : t.IsGen) : ∃ u : LB.Gen C, u.IsGen := by
  refine ⟨⟨fun i => res (la i) (s.s (a i)) * res (lb i) (t.s (b i))⟩, fun i j => unit_ext fun y hy => ?_⟩
  have ma : (𝟙 Y : Y ⟶ Y) y ∈ A.U (a i) ⊓ A.U (a j) := ⟨la i hy.1, la j hy.2⟩
  have mb : (𝟙 Y : Y ⟶ Y) y ∈ B.U (b i) ⊓ B.U (b j) := ⟨lb i hy.1, lb j hy.2⟩
  have ea := (gm_res _ y _ ma _).symm.trans ((congrArg (gm (𝟙 Y) y _) (hs (a i) (a j))).trans ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) rfl (gm_res _ y _ ma _))))
  have eb := (gm_res _ y _ mb _).symm.trans ((congrArg (gm (𝟙 Y) y _) (ht (b i) (b j))).trans ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) rfl (gm_res _ y _ mb _))))
  have v : ∀ i, y ∈ C.U i → gm (𝟙 Y) y (C.U i) (res (la i) (s.s (a i)) * res (lb i) (t.s (b i))) =
      gm (𝟙 Y) y (A.U (a i)) (s.s (a i)) * gm (𝟙 Y) y (B.U (b i)) (t.s (b i)) := fun i hi =>
    (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res _ y _ hi _) (gm_res _ y _ hi _))
  refine ((gm_res _ y _ hy _).trans ((v i hy.1).trans (congrArg₂ (· * ·) ea eb))).trans (Eq.symm ?_)
  refine ((map_mul _ _ _).trans (congrArg₂ (· * ·) (hg y i j hy.1 hy.2)
    ((gm_res _ y _ hy _).trans (v j hy.2)))).trans ?_
  exact mul_mul_mul_comm _ _ _ _
end GlobalTheory.LamCalc
