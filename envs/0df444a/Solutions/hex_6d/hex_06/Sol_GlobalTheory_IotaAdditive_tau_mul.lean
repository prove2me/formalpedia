-- Prove2me | solution 1 for GlobalTheory.IotaAdditive.tau_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:58:24.49386+00:00
-- url     : https://prove2.me/submissions/fd9959e6-4c08-4225-9b21-ab888b67631f

import Mathlib
import Definitions.hex_72.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SameUnifRefl
import Definitions.hex_32.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatIsoUnitGenerator
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatTorsionIsomorphism
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IotaPointsAdditive
import Theorems.hex_e6.hex_8a.Thm_GlobalTheory_IotaAdditive_val_eq_of_app_injective
import Theorems.hex_99.hex_a4.Thm_GlobalTheory_IotaAdditive_restrict_app_injective
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_IotaAdditive_tau_isGen
import Theorems.hex_2e.hex_c3.Thm_GlobalTheory_IotaAdditive_val_tau_generic
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_bf.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorsionFormCompare
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IotaAdditive
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {W : (Spec (CommRingCat.of R)).Opens}
namespace GlobalTheory.IotaAdditive
theorem _root_.solution (hB : D.TauBimult) (ψW : PsiOn D W) (a a' b : D.X) {T : Over (Spec (CommRingCat.of R))}
    (ρ : T ⟶ TW W) {z : T.left} {J} (hJ : Good D.P.L z J) :
    val (ψW.tau (a + a') b) ρ.left z J * th D z J (cP D T a) (cP D T a') (cP D T b) =
      val (ψW.tau a b) ρ.left z J * val (ψW.tau a' b) ρ.left z J := by
  have key := val_eq_of_app_injective D.P.isLB (jK R ∣_ W) (restrict_app_injective W)
    (LB.mulGen D.P.L _ _ _ _ (ψW.tau (a + a') b) (DegPre.cubAtT D (TW W) (cP D _ a) (cP D _ a') (cP D _ b)))
    (LB.mulGen D.P.L _ _ _ _ (ψW.tau a b) (ψW.tau a' b)) (fun U _ h => ?_)
    (mulGen_isGen _ _ _ _ _ _ _ (tau_isGen ψW _ _) (pullGen_isGen _ _ _ _ D.cub.isGen _))
    (mulGen_isGen _ _ _ _ _ _ _ (tau_isGen ψW _ _) (tau_isGen ψW _ _)) (fun y I hI => ?_) ρ.left z J hJ
  · have e := (val_mul hJ _ _ _).symm.trans (key.trans (val_mul hJ _ _ _))
    refine Eq.trans (congrArg₂ (· * ·) rfl ?_) e
    refine Eq.trans ?_ (val_cub D.cub ρ hJ (cP D _ a) (cP D _ a') (cP D _ b)).symm
    rw [comp_cP, comp_cP, comp_cP]
  · have p : ∀ x y w v : (TW W).left ⟶ D.P.A.left, ∏ i : ((PUnit ⊕ PUnit) ⊕ PUnit) ⊕ PUnit.{1},
        h (Sum.elim (Sum.elim (Sum.elim (fun _ => x) (fun _ => y)) (fun _ => w)) (fun _ => v) i) ^
          Sum.elim (Sum.elim (Sum.elim (fun _ => (-1 : ℤ)) (fun _ => - -1)) (fun _ => - -1)) (fun _ => -1) i =
        (h x)⁻¹ * h y * h w * (h v)⁻¹ := fun x y w v => by
      simp [Fintype.prod_sum_type]
    refine (prod_sum₂ (K' := thK) (U := U) _ (p (cP D _ (a + a' + b)).left (cP D _ (a + a')).left (cP D _ b).left
      (1 : TW W ⟶ D.P.A).left) (prod_cub (T := TW W) (U := U) (cP D _ a) (cP D _ a') (cP D _ b) h)).trans
      (Eq.trans ?_ (prod_sum₂ (U := U) _
        (p (cP D _ (a + b)).left (cP D _ a).left (cP D _ b).left (1 : TW W ⟶ D.P.A).left)
        (p (cP D _ (a' + b)).left (cP D _ a').left (cP D _ b).left (1 : TW W ⟶ D.P.A).left)).symm)
    simp only [cPoint_add]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · let T' : Over (Spec (CommRingCat.of R)) := Over.mk ((jK R ⁻¹ᵁ W).ι ≫ jK R)
    let κ : T' ⟶ TK R := Over.homMk (jK R ⁻¹ᵁ W).ι rfl
    let σ : T' ⟶ TW W := Over.homMk (jK R ∣_ W) (morphismRestrict_ι (jK R) W)
    have e := (val_mul hI _ _ _).symm.trans ((val_corr hI (hB a a' b) κ.left).trans (val_mul hI _ _ _))
    refine (val_mul hI _ _ _).trans (Eq.trans (congrArg₂ (· * ·) (val_tau_generic ψW _ _ hI) ?_) (e.trans
      ((val_mul hI _ _ _).trans (congrArg₂ (· * ·) (val_tau_generic ψW _ _ hI) (val_tau_generic ψW _ _ hI))).symm))
    refine (val_cub D.cub σ hI (cP D _ a) (cP D _ a') (cP D _ b)).trans
      (Eq.trans ?_ (val_cub D.cub κ hI (cP D _ a) (cP D _ a') (cP D _ b)).symm)
    simp only [comp_cP]
end GlobalTheory.IotaAdditive
