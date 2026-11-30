-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.sq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:21:39.226715+00:00
-- url     : https://prove2.me/submissions/13503d66-5e49-4356-b211-715a725fb4a8

import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Theorems.hex_3b.hex_d7.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_gen_unique__bac120d8d89c
import Theorems.hex_ad.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_ros
import Theorems.hex_90.hex_31.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_val__one_a756b7d774ac
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_3e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_N_one
import Theorems.hex_0f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cubN
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros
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
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
set_option maxHeartbeats 800000
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hG : GlobalFnsSt) (f g : D.P.A ⟶ D.P.A) [IsMonHom f] [IsMonHom g] (N : ℕ) (hfg : g ≫ f = 𝟙 D.P.A ^ (N + 1))
    (u₂ : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A g f) rosatiε)) (hu₂ : u₂.IsGen)
    (n₂ : LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u₂ (zero2 D.P.A)) (LB.oneGen D.P.L))
    (s : LB.Gen (LB.LinComb D.P.L (K := Fin 3) ![(𝟙 D.P.A : D.P.A ⟶ D.P.A).left, g.left, (1 : D.P.A ⟶ D.P.A).left]
      ![(N + 1 : ℕ), -1, -(N : ℤ)])) (hs : s.IsGen)
    (s₁ : ∀ (y : (𝟙_ (Over (Sp R))).left) J, Good D.P.L y J → val s (1 : 𝟙_ (Over (Sp R)) ⟶ D.P.A).left y J = 1)
    {T : Over (Sp R)} {z : T.left} {J} (hJ : Good D.P.L z J) (x m : T ⟶ D.P.A) :
    val s (x * m).left z J * (val₂ u₂ z J x (m ≫ g) * cubN (th D z J) (N + 1) 1 m x) =
      val s x.left z J * val s m.left z J := by
  let p := fst D.P.A D.P.A
  let q := snd D.P.A D.P.A
  obtain ⟨t, ht, vt⟩ := exists_cubN D.cub (1 : D.P.A ⊗ D.P.A ⟶ D.P.A) q p (N + 1)
  have ps : ∀ (y : D.P.A ⊗ D.P.A ⟶ D.P.A) {U : Type} [CommGroup U] (h : ((D.P.A ⊗ D.P.A).left ⟶ D.P.A.left) → U),
      ∏ i : Fin 3, h (y.left ≫ (![(𝟙 D.P.A : D.P.A ⟶ D.P.A).left, g.left, (1 : D.P.A ⟶ D.P.A).left] : Fin 3 → _) i) ^
        (![(N + 1 : ℕ), -1, -(N : ℤ)] : Fin 3 → ℤ) i = h y.left ^ ((N + 1 : ℕ) : ℤ) * h (y ≫ g).left ^ (-1 : ℤ) *
        h (1 : D.P.A ⊗ D.P.A ⟶ D.P.A).left ^ (-(N : ℤ)) := by
    intro y U _ h
    rw [Fin.prod_univ_three]
    show h (y ≫ 𝟙 _).left ^ _ * h (y ≫ g).left ^ _ * h (y ≫ 1).left ^ _ = _
    rw [Category.comp_id, MonObj.comp_one]; rfl
  have ev : ∀ {T : Over (Sp R)} (x m : T ⟶ D.P.A) {z : T.left} {J}, Good D.P.L z J →
      val (LB.mulGen D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ s (p * q).left) (LB.mulGen D.P.L _ _ _ _
        (LB.pullGen D.P.L _ _ u₂ (lift p (q ≫ g)).left) t)) (lift x m).left z J =
        val s (x * m).left z J * (val₂ u₂ z J x (m ≫ g) * cubN (th D z J) (N + 1) 1 m x) ∧
      val (LB.mulGen D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ s p.left) (LB.pullGen D.P.L _ _ s q.left)) (lift x m).left z J =
        val s x.left z J * val s m.left z J := fun x m z J hJ => by
    constructor
    · rw [val_mul hJ, val_mul hJ, val_pull hJ, val_ros _ _ hJ, vt _ _ z J hJ, ← Over.comp_left, MonObj.comp_mul,
        MonObj.comp_one, lift_snd_assoc, lift_fst, lift_snd]
    · rw [val_mul hJ, val_pull hJ, val_pull hJ, ← Over.comp_left, ← Over.comp_left, lift_fst, lift_snd]
  refine (ev x m hJ).1.symm.trans (Eq.trans (gen_unique₂ hG D.P.isAb D.P.isLB (fun U _ h => ?_)
    (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ hs _) (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ hu₂ _) ht))
    (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ hs _) (pullGen_isGen _ _ _ _ hs _)) (fun y I hI => ?_) _ _ z J hJ)
    (ev x m hJ).2)
  · refine (prod_sum₂ (K := Fin 3) (K' := Fin 3) (U := U) _ (ps p h) (ps q h)).trans (Eq.trans ?_
      (prod_sum₂ (K := Fin 3) (K' := Fin 6 ⊕ Fin 8) (U := U) _ (ps (p * q) h) (prod_sum₂ (K := Fin 6) (K' := Fin 8) (U := U) _
        (prod_ros g f p (q ≫ g) h) (Fin.prod_univ_eight _))).symm)
    have e : (q ≫ g) ≫ f = q ^ (N + 1) := by rw [Category.assoc, hfg, MonObj.comp_pow, Category.comp_id]
    rw [e, MonObj.mul_comp]
    simp only [Sum.elim_inr, Matrix.cons_val]
    rw [_root_.one_mul (q ^ (N + 1)), _root_.one_mul p, mul_comm (q ^ (N + 1)) p, mul_comm q p]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
    push_cast
    module
  · have C : IsCub (th D (T := 𝟙_ _) y I) := isCub_cubV D.cub hI
    rw [(ev 1 1 hI).1, (ev 1 1 hI).2, _root_.mul_one (1 : 𝟙_ (Over (Sp R)) ⟶ D.P.A), MonObj.one_comp, s₁ y I hI,
      val₂_one n₂ hI, C.N_one]
    simp
end ReciprocityTheory.ChartRestriction.G.DVR
