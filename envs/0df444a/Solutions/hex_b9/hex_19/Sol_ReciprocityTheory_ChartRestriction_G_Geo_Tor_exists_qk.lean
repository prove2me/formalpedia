-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_qk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:38:36.210453+00:00
-- url     : https://prove2.me/submissions/ff29dd89-cd62-4a9b-9f78-903e092312f6

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_74.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_mul_u
import Theorems.hex_f9.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_pow_b
import Theorems.hex_02.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Mult_pow
import Theorems.hex_65.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_pt
import Theorems.hex_0a.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gt_pt
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_52.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_gt
import Theorems.hex_31.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cubAt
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
include hJ
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {n : ℕ} (z : D.X) (b : TF (R := R) F ⟶ D.P.A) (v : D.X → _) (m : Mult (th D y J) (cP D _) b v)
    (hn : ∀ χ, (⟨b, v χ⟩ : Ex (isCub_cubV D.cub (T := TF (R := R) F) hJ) (cP D _ χ)) ^ n = ix (𝟙 _) hJ z χ) :
    ∃ q : QkPt D F n, q.y = z ∧ q.g.b = b ∧ ∀ χ, val (q.g.s χ) (𝟙 _) y J = v χ := by
  have C := isCub_cubV D.cub (T := TF (R := R) F) hJ
  obtain ⟨g, hb, hv⟩ := exists_gt_pt hJ b v m
  choose gs gb gv using fun i : ℕ => exists_gt_pt hJ _ _ (m.pow (h := C) (cPoint_add D _) i)
  refine ⟨⟨z, g, gs n, ⟨fun i => gs i, ⟨(gb 0).trans (pow_zero b), fun χ => corr_pt D.P.isLB (fun U _ h => ?_) ((gs 0).isGen χ)
    (fun i j => (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm) hJ
    ((gv 0 χ).trans (val_one _).symm)⟩, fun i => ?_, rfl⟩, ?_⟩, rfl, hb, hv⟩
  · show ∏ i, h (DegPre.gtφ D F (gs 0).b χ i) ^ DegPre.gtε i = _
    rw [prod_gt, gb, pow_zero, _root_.mul_one]; simp
  · have e : (gs (i + 1)).b = (gs i).b * g.b := by rw [gb, gb, hb, pow_succ]
    refine ⟨e, fun χ => corr_pt D.P.isLB (fun U _ h => ?_)
      (mulGen_isGen _ _ _ _ _ _ _ ((gs _).isGen χ) (pullGen_isGen _ _ _ _ D.cub.isGen _))
      (mulGen_isGen _ _ _ _ _ _ _ ((gs _).isGen χ) (g.isGen χ)) hJ
      (((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (gv (i + 1) χ) (val_cubAt hJ _ _ _))).trans (Eq.trans ?_
        ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (gv i χ) (hv χ))).symm))⟩
    · refine (prod_sum₂ (K := Fin 4) (K' := thK.{0}) (U := U) _ (prod_gt (gs (i + 1)).b χ h)
        (prod_cub (cP D _ χ) (gs i).b g.b h)).trans (Eq.trans ?_
        (prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _ (prod_gt (gs i).b χ h) (prod_gt g.b χ h)).symm)
      rw [e, _root_.mul_assoc (cP D _ χ)]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    · show _ * th D y J (cP D _ χ) (gs i).b g.b = _
      rw [pow_succ, Ex.mul_u, Ex.pow_b, gb, hb, inv_mul_cancel_right]
  · have e : (gs n).b = cP D _ z := (gb n).trans ((Ex.pow_b (h := C) ⟨b, v 0⟩ n).symm.trans (congrArg Ex.b (hn 0)))
    refine ⟨e, fun χ => corr_pt D.P.isLB (fun U _ h => ?_) ((gs n).isGen χ) (pullGen_isGen _ _ _ _
      (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (D.psi_gen _)
        (invGen_isGen _ _ _ _ (D.psi_gen _))) (invGen_isGen _ _ _ _ (D.psi_gen _)))
        (invGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ D.rig_gen _))) _) hJ
      ((gv n χ).trans ((congrArg Ex.u (hn χ)).trans (val_pull hJ _ _ _).symm))⟩
    have a : ∀ x, jFK (R := R) F ≫ ptK (D.c x) = (cP D (TF (R := R) F) x).left := fun x => (Category.assoc _ _ _).symm
    have a₀ : jFK (R := R) F ≫ (toUnit (TK R)).left ≫ eSec D.P.A = (1 : TF (R := R) F ⟶ D.P.A).left :=
      (Category.assoc _ _ _).symm
    rw [prod_gt, e]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, a, a₀, cPoint_add, neg_neg, zpow_neg,
      zpow_one, mul_comm (cP D _ z)]
    ac_rfl
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
