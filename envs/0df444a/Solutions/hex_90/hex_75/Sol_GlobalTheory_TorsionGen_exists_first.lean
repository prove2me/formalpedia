-- Prove2me | solution 1 for GlobalTheory.TorsionGen.exists_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:33:26.999053+00:00
-- url     : https://prove2.me/submissions/ca91863a-8305-49e0-87e0-d160df0f0c34

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_cd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdCocycleMul
import Theorems.hex_d0.hex_ba.Thm_GlobalTheory_TorsionGen_exists_telescope
import Theorems.hex_f0.hex_ae.Thm_P2M_GlobalTheory_TorsionGen_prod_law__a26d5197587a
import Theorems.hex_4b.hex_61.Thm_P2M_GlobalTheory_TorsionGen_comp_pow__354f5e2a93be
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsionGen
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : LB (G ⊗ G).left} (β : IsBiext G P)
namespace GlobalTheory.TorsionGen
theorem _root_.solution {T : Over S} (x a : T ⟶ G) (n : ℕ) :
    ∃ t : LB.Gen (LB.LinComb P (K := Fin 3) ![(lift (x ^ n) a).left, (lift (x ^ 0) a).left, (lift x a).left] ![1, -1, -n]),
      t.IsGen ∧ ∀ (T' : Over S) (ρ : T' ⟶ T) (z : T'.left) (J), Good P z J → val t ρ.left z J =
        ∏ k ∈ Finset.range n, val β.law1 (lift ((ρ ≫ x) ^ k) (lift (ρ ≫ x) (ρ ≫ a))).left z J := by
  obtain ⟨t, ht, hv⟩ := exists_telescope β.isLB (fun k => (lift (x ^ k) a).left) (lift x a).left _ _
    (fun k => LB.pullGen P _ _ β.law1 (lift (x ^ k) (lift x a)).left)
    (fun k => DVR.pullGen_isGen _ _ _ _ β.isGen1 _) (fun k U _ h => by
      refine (prod_law₁ (x ^ k) x a h).trans ?_
      rw [pow_succ]) n
  refine ⟨t, ht, fun T' ρ z J hJ => (hv _ _ z J hJ).trans (Finset.prod_congr rfl fun k _ => ?_)⟩
  refine (val_pull hJ _ _ _).trans ?_
  rw [← Over.comp_left, comp_lift, comp_lift, comp_pow']
end GlobalTheory.TorsionGen
