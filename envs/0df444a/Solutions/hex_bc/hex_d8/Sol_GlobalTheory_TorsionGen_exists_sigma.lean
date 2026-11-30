-- Prove2me | solution 1 for GlobalTheory.TorsionGen.exists_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:19.161827+00:00
-- url     : https://prove2.me/submissions/7fefc3c2-a3ff-491b-9515-1df2936af3db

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
import Theorems.hex_16.hex_8d.Thm_P2M_GlobalTheory_TorsionGen_prod_law__021cc77496ef
import Theorems.hex_90.hex_75.Thm_GlobalTheory_TorsionGen_exists_first
import Theorems.hex_53.hex_38.Thm_GlobalTheory_TorsionGen_exists_second
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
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
theorem _root_.solution {T : Over S} (x a : T ⟶ G) (n : ℕ) (hx : x ^ n = 1) (ψ : T.left ⟶ (G ⊗ G).left)
    (hψ : ψ = (lift x (a ^ n)).left) :
    ∃ σ : LB.Gen (LB.LinComb P (K := PUnit) (fun _ => ψ) (fun _ => 1)), σ.IsGen ∧
      ∀ (T' : Over S) (ρ : T' ⟶ T) (z : T'.left) (J), Good P z J → val σ ρ.left z J =
        (∏ k ∈ Finset.range n, val β.law2 (lift (ρ ≫ x) (lift ((ρ ≫ a) ^ k) (ρ ≫ a))).left z J) *
          (∏ k ∈ Finset.range n, val β.law1 (lift ((ρ ≫ x) ^ k) (lift (ρ ≫ x) (ρ ≫ a))).left z J)⁻¹ *
          (val β.law2 (lift (ρ ≫ x) (lift (1 : T' ⟶ G) (1 : T' ⟶ G))).left z J)⁻¹ := by
  obtain ⟨t₁, g₁, v₁⟩ := exists_first β x a n
  obtain ⟨t₂, g₂, v₂⟩ := exists_second β x a n
  obtain ⟨σ, hσ, hv⟩ := exists_gen β.isLB (K' := PUnit) (φ' := fun _ => ψ) (ε' := fun _ => 1) (fun U _ h => by
      refine Eq.trans (DVR.prod_sum₂ (K := Fin 3 ⊕ Fin 3) (K' := ULift (Fin 3)) (U := U) _
        (DVR.prod_sum₂ (K := Fin 3) (K' := Fin 3) (U := U) _ rfl (DVR.prod_neg _ _ rfl))
        (DVR.prod_neg _ _ (prod_law₂ x 1 1 h))) ?_
      rw [hx, hψ]
      apply Additive.ofMul.injective
      simp [Fin.prod_univ_succ, ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow]
      try module)
    (LB.mulGen P _ _ _ _ (LB.mulGen P _ _ _ _ t₂ (LB.invGen P _ _ t₁))
      (LB.invGen P _ _ (LB.pullGen P _ _ β.law2 (lift x (lift (1 : T ⟶ G) (1 : T ⟶ G))).left)))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ g₂ (DVR.invGen_isGen _ _ _ _ g₁))
      (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ β.isGen2 _)))
  refine ⟨σ, hσ, fun T' ρ z J hJ => ?_⟩
  refine (hv _ _ z J hJ).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans
    (congrArg₂ (· * ·) (v₂ T' ρ z J hJ) ((val_inv _ _).trans (congrArg (·⁻¹) (v₁ T' ρ z J hJ)))))
    ((val_inv _ _).trans (congrArg (·⁻¹) ((val_pull hJ _ _ _).trans ?_)))))
  rw [← Over.comp_left, comp_lift, comp_lift, MonObj.comp_one]
end GlobalTheory.TorsionGen
