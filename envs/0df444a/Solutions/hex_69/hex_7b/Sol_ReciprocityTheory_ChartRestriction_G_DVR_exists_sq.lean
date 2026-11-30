-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.exists_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:40:00.5965+00:00
-- url     : https://prove2.me/submissions/45e9f278-de9e-42ac-a000-599c0d24b399

import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_f4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_DVR_act_nsmul
import Theorems.hex_ca.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ppow
import Theorems.hex_11.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ros_right_one
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_3e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_N_one
import Theorems.hex_0f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cubN
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O D.X]
set_option maxHeartbeats 800000
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hG : GlobalFnsSt) (oa : D.OAct O) (w0 : O) (hw : TraceFormTwistIso D oa w0) (a : O) (N : ℕ)
    (haa : star a * a = ((N + 1 : ℕ) : O)) :
    ∃ s : LB.Gen (LB.LinComb D.P.L (K := Fin 3) ![(𝟙 D.P.A : D.P.A ⟶ D.P.A).left, (oa.onB.act a).left,
        (1 : D.P.A ⟶ D.P.A).left] ![(N + 1 : ℕ), -1, -(N : ℤ)]), s.IsGen ∧
      ∀ (T : Over (Sp R)) (z : T.left) (J), Good D.P.L z J → val s (1 : T ⟶ D.P.A).left z J = 1 := by
  have := oa.onB.hom a
  have := oa.onB.hom (star a)
  have := oa.onB.hom w0
  obtain ⟨u₂, hu₂, n₂⟩ := exists_ros hG D.P.isAb D.P.isLB _ _ (oa.onB.rosati a)
  obtain ⟨u₀, hu₀, n₀, -⟩ := hw
  let g := oa.onB.act a
  let f := oa.onB.act (star a)
  let w := oa.onB.act w0
  let x : D.P.A ⟶ D.P.A := 𝟙 _
  obtain ⟨t, ht, vt⟩ := exists_cubN D.cub (1 : D.P.A ⟶ D.P.A) w x (N + 1)
  have hz : (g ≫ w) ≫ f = w ^ (N + 1) := by
    rw [← oa.onB.map_mul, ← oa.onB.map_mul, ← act_nsmul, ← haa]; congr 1; ring
  have pW : ∀ (y : D.P.A ⟶ D.P.A) {U : Type} [CommGroup U] (h : (D.P.A.left ⟶ D.P.A.left) → U),
      ∏ i : Fin 4, h (y.left ≫ (![(padd D.P.A (𝟙 _) w).left, 𝟙 D.P.A.left, w.left, (toUnit D.P.A ≫ η[D.P.A]).left] :
        Fin 4 → _) i) ^ (![1, -2, -1, 2] : Fin 4 → ℤ) i =
      h (y * (y ≫ w)).left * h y.left ^ (-2 : ℤ) * (h (y ≫ w).left)⁻¹ * h (1 : D.P.A ⟶ D.P.A).left ^ (2 : ℤ) := by
    intro y U _ h
    have e₀ : y ≫ padd D.P.A (𝟙 _) w = y * (y ≫ w) := (MonObj.comp_mul _ _ _).trans (by rw [Category.comp_id])
    have e₃ : y ≫ toUnit D.P.A ≫ η[D.P.A] = 1 := MonObj.comp_one (M := D.P.A) y
    rw [Fin.prod_univ_four]
    show h (y ≫ padd D.P.A (𝟙 _) w).left ^ (1 : ℤ) * h (y.left ≫ 𝟙 _) ^ (-2 : ℤ) * h (y ≫ w).left ^ (-1 : ℤ) *
      h (y ≫ toUnit D.P.A ≫ η[D.P.A]).left ^ (2 : ℤ) = _
    rw [e₀, e₃, Category.comp_id, zpow_one, zpow_neg_one]
  obtain ⟨s, hs, vs⟩ := exists_gen D.P.isLB (K' := Fin 3) (φ' := ![x.left, g.left, (1 : D.P.A ⟶ D.P.A).left])
    (ε' := ![(N + 1 : ℕ), -1, -(N : ℤ)]) (fun U _ h => by
      refine (prod_sum₂ (K := Fin 4 ⊕ Fin 4) (K' := Fin 6 ⊕ Fin 8) (U := U) _
        (prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _ (pW g h) (prod_neg _ _ (ppow _ _ (N + 1) (pW x h))))
        (prod_sum₂ (K := Fin 6) (K' := Fin 8) (U := U) _ (prod_neg _ _ (prod_ros g f x (g ≫ w) h))
          (prod_neg _ _ (Fin.prod_univ_eight _)))).trans ?_
      have a₁ : x ≫ w = w := Category.id_comp _
      have a₂ : x ≫ g = g := Category.id_comp _
      rw [hz, a₁, a₂, Fin.prod_univ_three]
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val]
      rw [_root_.one_mul (w ^ (N + 1)), _root_.one_mul x, mul_comm (w ^ (N + 1)) x, mul_comm w x]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow]
      push_cast
      module)
    (LB.mulGen D.P.L _ _ _ _ (LB.mulGen D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u₀ g.left)
      (LB.invGen D.P.L _ _ (GeneratorPullback.powGen D.P.L _ _ (LB.pullGen D.P.L _ _ u₀ x.left) (N + 1))))
      (LB.mulGen D.P.L _ _ _ _ (LB.invGen D.P.L _ _ (LB.pullGen D.P.L _ _ u₂ (lift x (g ≫ w)).left)) (LB.invGen D.P.L _ _ t)))
    (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ hu₀ _) (invGen_isGen _ _ _ _
      (powGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ hu₀ _) _))) (mulGen_isGen _ _ _ _ _ _ _
      (invGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ hu₂ _)) (invGen_isGen _ _ _ _ ht)))
  refine ⟨s, hs, fun T z J hJ => ?_⟩
  have C : IsCub (cubV D.cub z J) := isCub_cubV D.cub hJ
  have w₀ : val u₀ (1 : T ⟶ D.P.A).left z J = 1 :=
    (val_pull hJ u₀ (eSec D.P.A) T.hom).symm.trans ((val_corr hJ n₀ _).trans (val_one _))
  have g₁ : (1 : T ⟶ D.P.A).left ≫ g.left = (1 : T ⟶ D.P.A).left :=
    congrArg (fun q => q.left) (MonObj.one_comp (X := T) g)
  have x₁ : (1 : T ⟶ D.P.A) ≫ x = 1 := Category.comp_id _
  have b₁ : val (LB.pullGen D.P.L _ _ u₀ g.left) (1 : T ⟶ D.P.A).left z J = 1 := by rw [val_pull hJ, g₁, w₀]
  have b₂ : val (LB.pullGen D.P.L _ _ u₀ x.left) (1 : T ⟶ D.P.A).left z J = 1 := by
    rw [val_pull hJ, ← Over.comp_left, x₁, w₀]
  have b₃ := ros_right_one hG u₂ hu₂ n₂ hJ x (g ≫ w) (MonObj.one_comp (g ≫ w))
  have b₄ : val t (1 : T ⟶ D.P.A).left z J = 1 := by rw [vt T 1 z J hJ, x₁, C.N_one]
  rw [vs _ _ z J hJ, val_mul hJ, val_mul hJ, val_mul hJ, val_inv, val_inv, val_inv, val_pow, b₁, b₂, b₃, b₄]
  simp
end ReciprocityTheory.ChartRestriction.G.DVR
