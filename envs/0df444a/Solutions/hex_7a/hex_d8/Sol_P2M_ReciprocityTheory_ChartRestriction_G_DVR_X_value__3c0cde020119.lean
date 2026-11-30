-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_DVR_X_value__3c0cde020119
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:25:55.152294+00:00
-- url     : https://prove2.me/submissions/5cdeaa80-48be-4f15-a290-795844807cd8

import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Theorems.hex_b6.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_sq_val
import Theorems.hex_2b.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tauK_symm
import Theorems.hex_69.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tauK_nsmul
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_ca.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ppow
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_3e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_N_one
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_44.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_add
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
theorem _root_.solution (hGF : GlobalFnsSt) (hB : D.TauBimult) (oa : D.OAct O) (w0 : O) (hΨ : TraceFormTwistIso D oa w0)
    (a : O) (N : ℕ) (hN : a * star a = (N : O)) (hN1 : 1 ≤ N) (k : ℕ)
    (X : LB.Gen (LB.LinComb D.P.L (K := Fin 2) ![𝟙 D.P.A.left, (oa.onB.act a).left]
        ![((k * N : ℕ) : ℤ), -(k : ℤ)])) (hX : X.IsGen)
    (hXn : LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ X (eSec D.P.A))
        (GeneratorPullback.powGen D.P.L _ _ D.rig (k * (N - 1))))
    (mu : D.X) :
    LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ X (ptK (D.c mu)))
      (LB.mulGen D.P.L _ _ _ _
        (GeneratorPullback.powGen D.P.L _ _ (LB.invGen D.P.L _ _ (D.psi mu)) (k * N))
        (GeneratorPullback.powGen D.P.L _ _ (D.psi (a • mu)) k)) := by
  obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have := oa.onB.hom a
  have := oa.onB.hom (star a)
  have := oa.onB.hom w0
  have haa : star a * a = ((N + 1 : ℕ) : O) := (mul_comm _ _).trans hN
  obtain ⟨u₂, hu₂, n₂⟩ := exists_ros hGF D.P.isAb D.P.isLB _ _ (oa.onB.rosati a)
  obtain ⟨u₀, hu₀, n₀, hψ⟩ := hΨ
  obtain ⟨s, hs, vs⟩ := exists_sq_val oa w0 a N haa u₀ hu₀ u₂ hu₂
  have vX : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (J), Good D.P.L z J → val X r z J = val s r z J ^ k *
      val (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig (r ≫ D.P.A.hom) z J ^ (k * N) := by
    intro Z r z J hJ
    have ev : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (J), Good D.P.L z J → val (LB.mulGen D.P.L _ _ _ _
        (GeneratorPullback.powGen D.P.L _ _ s k) (GeneratorPullback.powGen D.P.L _ _ (LB.pullGen D.P.L (fun _ : PUnit => eSec D.P.A) (fun _ => 1) D.rig
          D.P.A.hom) (k * N))) r z J = val s r z J ^ k * val (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A)
          (ε := fun _ => 1) D.rig (r ≫ D.P.A.hom) z J ^ (k * N) := fun Z r z J hJ => by
      rw [val_mul hJ, val_pow, val_pow, val_pull hJ]
    refine (gen_unique' D.P.isLB (fun U _ h => ?_) D.P.A.hom (eSec D.P.A) (Over.w η[D.P.A]) (hGF _ _ D.P.isAb).2 hX
      (mulGen_isGen _ _ _ _ _ _ _ (powGen_isGen _ _ _ _ hs _) (powGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ D.rig_gen _) _))
      (fun y I hI => ?_) Z r z J hJ).trans (ev Z r z J hJ)
    · refine (prod_sum₂ (K := Fin 3) (K' := PUnit) (U := U) _ (ppow _ _ k (Fin.prod_univ_three _))
        (ppow _ _ (k * N) (c := h (1 : D.P.A ⟶ D.P.A).left) ((Fintype.prod_unique _).trans (zpow_one _)))).trans ?_
      rw [Fin.prod_univ_two]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow, ofMul_pow, Sum.elim_inl, Matrix.cons_val, Over.id_left, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      push_cast
      module
    · have C : IsCub (cubV D.cub (T := 𝟙_ _) y I) := isCub_cubV D.cub hI
      have e₁ : (1 : 𝟙_ (Over (Sp R)) ⟶ D.P.A).left = eSec D.P.A := Category.id_comp _
      have w₀ : val u₀ (1 : 𝟙_ (Over (Sp R)) ⟶ D.P.A).left y I = 1 :=
        (val_pull hI u₀ (eSec D.P.A) (𝟙 _)).symm.trans ((val_corr hI n₀ _).trans (val_one _))
      have r₂ : val₂ u₂ y I (1 : 𝟙_ (Over (Sp R)) ⟶ D.P.A) 1 = 1 := by
        have e := (ros_add D.cub hGF D.P.isAb _ _ u₂ hu₂ n₂ (T := 𝟙_ _) hI 1 1 1).2
        rw [_root_.mul_one, C.face, MonObj.one_comp, C.face, _root_.mul_one, _root_.one_mul] at e
        exact mul_eq_left.1 e.symm
      have s₁ := vs (𝟙_ _) 1 y I hI
      rw [MonObj.one_comp (oa.onB.act a), MonObj.one_comp (oa.onB.act a ≫ oa.onB.act w0), w₀, r₂, C.N_one, e₁] at s₁
      have a₁ := val_corr hI hXn (𝟙 _)
      rw [val_pull hI, Category.id_comp] at a₁
      refine a₁.trans (Eq.trans ?_ (ev _ _ y I hI).symm)
      rw [s₁, show eSec D.P.A ≫ D.P.A.hom = 𝟙 _ from Over.w η[D.P.A]]
      exact (val_pow _ _ _ _ _).trans (by simp)
  refine corr_of_val D.P.isLB fun y J hJ => ?_
  have cf : ∀ (x : O) χ, cP D (TK R) (x • χ) = cP D (TK R) χ ≫ oa.onB.act x := fun x χ => by
    rw [cP, oa.c_lin, ← Category.assoc]; rfl
  have W : ∀ χ, val (D.tau χ (w0 • χ)) (𝟙 _) y J * val u₀ (cP D (TK R) χ).left y J =
      val (D.psi χ) (𝟙 _) y J * val D.rigK (𝟙 _) y J := fun χ => by
    have e := (val_mul hJ _ _ _).symm.trans ((val_corr hJ (hψ χ) (𝟙 _)).trans (val_mul hJ _ _ _))
    rwa [val_pull hJ, Category.id_comp] at e
  have B := (val_mul hJ _ _ _).symm.trans (val_corr hJ (oa.tau_bal a u₂ hu₂ n₂ mu (w0 • a • mu)) (𝟙 _))
  rw [val_pull hJ, Category.id_comp] at B
  have sm : star a • w0 • a • mu = (N + 1) • w0 • mu := by
    rw [smul_smul, smul_smul, mul_right_comm, haa, mul_smul, Nat.cast_smul_eq_nsmul]
  have B₀ : val (D.tau (a • mu) (w0 • a • mu)) (𝟙 _) y J * val₂ u₂ y J (cP D (TK R) mu) (cP D (TK R) (w0 • a • mu)) =
      val (D.tau mu (star a • w0 • a • mu)) (𝟙 _) y J := B
  have B' := B₀.trans ((congrArg (fun q => val (D.tau mu q) (𝟙 _) y J) sm).trans (tauK_symm hJ _ _))
  have T := tauK_nsmul hJ hB (w0 • mu) mu (N + 1)
  rw [tauK_symm hJ (w0 • mu) mu] at T
  have S := vs _ (cP D (TK R) mu) y J hJ
  rw [← Category.assoc, ← cf, ← cf, ← cf] at S
  have Rg : val (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig
      ((cP D (TK R) mu).left ≫ D.P.A.hom) y J = val D.rigK (𝟙 _) y J := by
    rw [Over.w]; exact ((val_pull hJ _ _ _).trans (by rw [Category.id_comp]; rfl)).symm
  rw [val_pull hJ, Category.id_comp, val_mul hJ, val_pow, val_pow, val_inv]
  refine (vX _ (cP D (TK R) mu).left y J hJ).trans ?_
  have S' : val s (cP D (TK R) mu).left y J * val D.rigK (𝟙 _) y J ^ N =
      (val (D.psi mu) (𝟙 _) y J)⁻¹ ^ (N + 1) * val (D.psi (a • mu)) (𝟙 _) y J := by
    rw [S]
    apply Additive.ofMul.injective
    have E := fun {p q : ((TK R).left.presheaf.stalk y)ˣ} (e : p = q) => congrArg Additive.ofMul e
    have w₁ := E (W (a • mu)); have w₂ := E (congrArg (· ^ (N + 1)) (W mu)); have b := E B'; have t := E T
    simp only [ofMul_mul, ofMul_inv, ofMul_pow] at w₁ w₂ b t ⊢
    linear_combination (norm := module) w₁ - w₂ - b - t
  rw [Rg, mul_comm k N, pow_mul, ← mul_pow, S', mul_pow, ← pow_mul, mul_comm (N + 1) k]
end ReciprocityTheory.ChartRestriction.G.DVR
