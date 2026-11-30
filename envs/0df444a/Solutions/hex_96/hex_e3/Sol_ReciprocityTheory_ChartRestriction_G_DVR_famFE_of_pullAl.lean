-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.famFE_of_pullAl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:51:50.248804+00:00
-- url     : https://prove2.me/submissions/ac1178b7-02d1-4eda-9cc3-37106fdd55db

import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Theorems.hex_3c.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cubN_mul
import Theorems.hex_92.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ros_swap
import Theorems.hex_12.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ros_pow
import Theorems.hex_a0.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sq_add
import Theorems.hex_66.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sq_at_c
import Theorems.hex_b2.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pull_val
import Theorems.hex_f4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_DVR_act_nsmul
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_e0.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_nsmul
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_69.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_sq
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_b4.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_symm
import Theorems.hex_78.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_trF_eq
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr
import Theorems.hex_89.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_uVal_id
import Theorems.hex_ba.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_famMult
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_44.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_add
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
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
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X]
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {D : DegData V (maximalIdeal V)} {F : Type} [Field F]
  [Algebra (FractionRing V) F] {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
set_option maxHeartbeats 1600000
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hG : GlobalFnsSt) (oa : D.toPre.OAct O) (w0 : O) (hw : TraceFormTwistIso D.toPre oa w0) (a : O) (N : ℕ)
    (hN : a * star a = (N : O)) (hN1 : 1 ≤ N) (k : ℕ) (s : Fam D.toPre F k)
    (s' : ∀ β : D.toPre.X, LB.Sec (LB.LinComb D.toPre.P.L (DegPre.famφ D.toPre F β) (DegPre.famε (k * N))))
    (h₁ : ∀ χ : D.toPre.X, ∃ u : LB.Gen (LB.LinComb D.toPre.P.L (pullφ D F oa a χ) (pullε k N)), u.IsGen ∧
      LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u (DegPre.zF D.toPre F).left)
        (LB.pullGen D.toPre.P.L _ _ (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK (k * (N - 1))) (jFK (R := V) F)) ∧
      GeneratorPullback.SecRel D.toPre.P.L (DegPre.famφ D.toPre F (star a • χ)) (DegPre.famε (k * N)) (s' (star a • χ))
        (DegPre.famφ D.toPre F χ) (DegPre.famε k) (s.s χ) (aF D F oa a).left (pullφ D F oa a χ) (pullε k N) u)
    (h₂ : ∀ β : D.toPre.X, (∀ χ, β ≠ star a • χ) → ∀ j, (s' β).f j = 0) : DegPre.FamFE D.toPre F (k * N) s' := by
  obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  intro mu α u hu hc
  refine (secRel_iff D.toPre.P.isLB _ _ _ _ _ _ _ _ _ u).2 fun y J hJ => ?_
  have haa : star a * a = ((N + 1 : ℕ) : O) := (mul_comm _ _).trans hN
  have sm : ∀ χ, star a • (χ + k • a • mu) = star a • χ + (k * (N + 1)) • mu := fun χ => by
    rw [smul_add, smul_comm (star a) k, smul_smul (star a), haa, Nat.cast_smul_eq_nsmul, ← mul_nsmul']
  by_cases hα : ∃ χ, α = star a • χ
  swap
  · have z₁ : ∀ j, (s' α).f j = 0 := h₂ α fun χ h => hα ⟨χ, h⟩
    have z₂ : ∀ j, (s' (α + (k * (N + 1)) • mu)).f j = 0 := h₂ _ fun χ h => hα ⟨χ - k • a • mu, by
      have := sm (χ - k • a • mu)
      rw [sub_add_cancel, ← h] at this
      exact (add_right_cancel this)⟩
    exact ((congrArg (gs _ y _) (z₂ _)).trans (gs_zero _ y _ (hJ.mem _ _))).trans ((congrArg (· * _)
      ((congrArg (gs _ y _) (z₁ _)).trans (gs_zero _ y _ (hJ.mem _ _)))).trans (zero_mul _)).symm
  obtain ⟨χ, rfl⟩ := hα
  have := oa.onB.hom a
  have := oa.onB.hom (star a)
  have hr := oa.onB.rosati (star a)
  have hbal := oa.tau_bal (star a)
  rw [star_star] at hr hbal
  obtain ⟨u₁, hu₁, n₁⟩ := exists_ros hG D.toPre.P.isAb D.toPre.P.isLB _ _ hr
  obtain ⟨u₂, hu₂, n₂⟩ := exists_ros hG D.toPre.P.isAb D.toPre.P.isLB _ _ (oa.onB.rosati a)
  obtain ⟨q, hq, q₁⟩ := exists_sq hG oa w0 hw a N haa
  let σ : DegPre.BF D.toPre F ⟶ TF (R := V) F := fst _ _
  let x := DegPre.prB D.toPre F
  let κ : DegPre.BF D.toPre F ⟶ TK V := Over.homMk (σ.left ≫ jFK (R := V) F) ((Category.assoc _ _ _).trans (Over.w σ))
  have cf : ∀ (b : O) ψ, cP D.toPre (DegPre.BF D.toPre F) (b • ψ) = cP D.toPre _ ψ ≫ oa.onB.act b := fun b ψ => by
    rw [cP, oa.c_lin, ← Category.assoc]; rfl
  have C : IsCub (th D.toPre (T := DegPre.BF D.toPre F) y J) := isCub_cubV D.toPre.cub hJ
  have af : aF D F oa a ≫ x = x ≫ oa.onB.act a := lift_snd _ _
  have as : aF D F oa a ≫ σ = σ := lift_fst _ _
  have hm : ∀ ψ, σ ≫ cP D.toPre _ ψ = cP D.toPre _ ψ := comp_cP D.toPre σ

  obtain ⟨v₁, hv₁, c₁, r₁⟩ := h₁ (χ + k • a • mu)
  obtain ⟨v₂, hv₂, c₂, r₂⟩ := h₁ χ
  obtain ⟨⟨v₃, hv₃, c₃⟩, vv₃⟩ := gen_fe (D := D.toPre) (F := F) hG k (a • mu) χ
  have e₁ := (secRel_iff D.toPre.P.isLB _ _ _ _ _ _ _ _ _ v₁).1 r₁ _ (𝟙 (DegPre.BF D.toPre F) :).left y J hJ
  have e₂ := (secRel_iff D.toPre.P.isLB _ _ _ _ _ _ _ _ _ v₂).1 r₂ _ (DegPre.trPt D.toPre F (cP D.toPre _ mu)).left y J hJ
  have e₃ := (secRel_iff D.toPre.P.isLB _ _ _ _ _ _ _ _ _ v₃).1 (s.fe (a • mu) χ v₃ hv₃ c₃) _ (aF D F oa a).left y J hJ
  have e₄ := (gen_fe hG (k * (N + 1)) mu (star a • χ)).2 u hu hc _ (𝟙 _) y J hJ
  rw [pull_val hG oa a N k _ u₁ hu₁ n₁ q hq q₁ v₁ hv₁ c₁ (𝟙 _) hJ, Category.id_comp, Category.id_comp, Over.id_left,
    Category.id_comp, sm] at e₁
  rw [pull_val hG oa a N k _ u₁ hu₁ n₁ q hq q₁ v₂ hv₂ c₂ _ hJ, tr_pr, tr_fst, hm, ← Over.comp_left] at e₂
  rw [vv₃ v₃ hv₃ c₃ _ _ y J hJ, trF_eq, ← Over.comp_left, as, uVal, ← Category.assoc, as, af, hm, val_famMult σ hJ] at e₃
  rw [uVal_id, Category.id_comp, Over.id_left, hm, val_famMult σ hJ] at e₄
  have cm : DegPre.trPt D.toPre F (cP D.toPre _ mu) ≫ aF D F oa a =
      aF D F oa a ≫ DegPre.trPt D.toPre F (cP D.toPre _ (a • mu)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, tr_fst]; exact (congrArg (_ ≫ ·) as).trans ((tr_fst _ _ _).trans as.symm)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) af).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
      refine Eq.trans ?_ (congrArg (aF D F oa a ≫ ·) (tr_pr D.toPre F _)).symm
      rw [← Category.assoc, tr_pr, MonObj.mul_comp, MonObj.comp_mul, hm, hm, comp_cP, cf]
      exact congrArg₂ (· * ·) af.symm rfl
  rw [cm] at e₂
  rw [Category.id_comp, trF_eq, e₁, e₂, e₃, e₄]
  refine (_root_.mul_assoc _ _ _).trans (Eq.trans (congrArg₂ (· * ·) rfl ((Units.val_mul _ _).symm.trans
    (Eq.trans (congrArg Units.val ?_) (Units.val_mul _ _)))) (_root_.mul_assoc _ _ _).symm)
  have gf : oa.onB.act a ≫ oa.onB.act (star a) = 𝟙 D.toPre.P.A ^ (N + 1) := by
    rw [← oa.onB.map_mul, haa, ← _root_.mul_one ((N + 1 : ℕ) : O), act_nsmul, oa.onB.map_one]
  have mN : cP D.toPre (DegPre.BF D.toPre F) (a • mu) ≫ oa.onB.act (star a) = cP D.toPre _ mu ^ (N + 1) := by
    rw [cf, Category.assoc, gf, MonObj.comp_pow, Category.comp_id]
  have f₁ := ros_pow hG _ _ u₁ hu₁ n₁ hJ (cP D.toPre (DegPre.BF D.toPre F) χ) (cP D.toPre _ (a • mu)) x k
  rw [mN, ← cf] at f₁
  have f₂ := (ros_add D.toPre.cub hG D.toPre.P.isAb _ _ u₁ hu₁ n₁ (T := DegPre.BF D.toPre F) hJ x (cP D.toPre _ mu)
    (cP D.toPre _ χ)).2
  rw [← cf, ← cf] at f₂
  have f₃₀ := (val_mul hJ _ _ _).symm.trans (val_corr hJ (hbal u₁ hu₁ n₁ χ mu) κ.left)
  have f₃₁ : val (LB.pullGen D.toPre.P.L _ _ u₁ (D.toPre.pt2 χ mu)) κ.left y J =
      val₂ u₁ y J (cP D.toPre (DegPre.BF D.toPre F) χ) (cP D.toPre _ mu) := by
    rw [val_pull hJ, val₂, ← comp_cP D.toPre κ, ← comp_cP D.toPre κ mu, ← comp_lift]; rfl
  have f₃ : val (D.toPre.tau mu (star a • χ)) (σ.left ≫ jFK (R := V) F) y J *
      val₂ u₁ y J (cP D.toPre (DegPre.BF D.toPre F) χ) (cP D.toPre _ mu) =
      val (D.toPre.tau (a • mu) χ) (σ.left ≫ jFK (R := V) F) y J :=
    (congrArg₂ (· * ·) (tau_symm σ hJ _ _) f₃₁.symm).trans (f₃₀.trans (tau_symm σ hJ _ _))
  have f₄ : val q (cP D.toPre (DegPre.BF D.toPre F) mu).left y J * val D.toPre.rigK (σ.left ≫ jFK (R := V) F) y J ^ N =
      (val (D.toPre.psi mu) (σ.left ≫ jFK (R := V) F) y J)⁻¹ ^ (N + 1) *
        val (D.toPre.psi (a • mu)) (σ.left ≫ jFK (R := V) F) y J :=
    sq_at_c hG D.tau_bimult oa w0 hw a N hN q hq q₁ κ hJ mu
  have f₅ := sq_add hG _ _ N gf u₂ hu₂ n₂ q hq (fun y J hJ => q₁ _ y J hJ) (T := DegPre.BF D.toPre F) hJ x (cP D.toPre _ mu)
  rw [ros_swap hG D.toPre.P.isAb D.toPre.P.isLB _ _ u₁ hu₁ n₁ u₂ hu₂ n₂ hJ, ← cf] at f₅
  have f₇ := cubN_mul C k (N + 1) (cP D.toPre _ (star a • χ)) (cP D.toPre _ mu) x
  rw [cPoint_add, cPoint_nsmul, val_pow, val_pow, val_pow, val_pow, f₇]
  apply Additive.ofMul.injective
  have E := fun {p q : ((DegPre.BF D.toPre F).left.presheaf.stalk y)ˣ} (e : p = q) => congrArg Additive.ofMul e
  have g₁ := E f₁; have g₂ := E f₂; have g₃ := E f₃; have g₄ := E (congrArg (· ^ k) f₄); have g₅ := E (congrArg (· ^ k) f₅)
  simp only [ofMul_mul, ofMul_inv, ofMul_pow] at g₁ g₂ g₃ g₄ g₅ ⊢
  linear_combination (norm := module) g₁ - g₂ - g₃ - g₄ - g₅
end ReciprocityTheory.ChartRestriction.G.DVR
