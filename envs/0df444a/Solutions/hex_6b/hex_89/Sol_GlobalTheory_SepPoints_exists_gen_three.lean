-- Prove2me | solution 1 for GlobalTheory.SepPoints.exists_gen_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:17:56.505367+00:00
-- url     : https://prove2.me/submissions/d8b04b85-3aab-4ca3-80db-3865af5dc091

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
import Theorems.hex_c8.hex_1c.Thm_GlobalTheory_SepPoints_exists_gen_cube_pow
import Theorems.hex_c6.hex_c7.Thm_GlobalTheory_AbSquare_exists_gen_of_mem_chart
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub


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
namespace GlobalTheory.SepPoints
theorem _root_.solution (hL : L.IsLB) (t : LB.Gen (Theta G L)) (ht : t.IsGen) {T : Over S}
    (a b c z : T ⟶ G) (m : ℕ) (hc : a * b ^ m * c = 1) (i : Fin 4 → L.ι)
    (hi : ∀ k (y : T.left),
      (![a.left, b.left, c.left, (1 : T ⟶ G).left] k) y ∈ L.U (i k)) :
    ∃ u : LB.Gen (LB.LinComb L (K := Fin 4)
      ![z.left, (a * z).left, (b * z).left, (c * z).left] ![m + 2, -1, -m, -1]),
      u.IsGen := by
  obtain ⟨w, hw⟩ := AbSquare.exists_gen_of_mem_chart hL _ ![-1, -m, -1, m + 2] i hi
  obtain ⟨n, hn⟩ := exists_gen_cube_pow hL t ht a b z m
  obtain ⟨u, hu, -⟩ := exists_gen hL
    (φ' := ![z.left, (a * z).left, (b * z).left, (c * z).left])
    (ε' := ![m + 2, -1, -m, -1]) (fun U _ h => by
      refine ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) (Fintype.prod_sum_type _)
        (prod_cub (a * b ^ m) c z h))).trans ?_
      rw [hc, _root_.one_mul z]
      apply Additive.ofMul.injective
      simp [Fin.prod_univ_succ, ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow]
      module)
    (LB.mulGen L _ _ _ _ (LB.mulGen L _ _ _ _ w n)
      (LB.pullGen L (thφ G (x3 G)) thε t (lift (a * b ^ m) (lift c z)).left))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ hw hn)
      (DVR.pullGen_isGen _ _ _ _ ht _))
  exact ⟨u, hu⟩
end GlobalTheory.SepPoints
