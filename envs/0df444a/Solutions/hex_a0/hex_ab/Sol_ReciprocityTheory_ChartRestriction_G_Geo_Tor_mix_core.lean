-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.mix_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:29:42.195578+00:00
-- url     : https://prove2.me/submissions/64e3e9c9-2ad9-48ce-b195-cff0232c305e

import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Theorems.hex_b1.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_of_val
import Theorems.hex_06.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isMonHom_mulA
import Theorems.hex_cb.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_end
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_dc.hex_bf.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_pow__77614fd0cfe1
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_a1.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_cub
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul
import Theorems.hex_7c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_of_dvd
import Theorems.hex_d2.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_unique
import Theorems.hex_66.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_commute_of
import Theorems.hex_5e.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_sym_one
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_28.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGeo_one
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_44.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_nu_pull
import Theorems.hex_b8.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_mulN
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_ae.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_symLift_geo
import Theorems.hex_d1.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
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
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A}
set_option maxHeartbeats 4000000
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (c : CubicalStr A L) (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hsym : L.IsSymmetric) {g n M : ℕ}
    (hM : M = g * n) (hN : Odd M) (p q f f' : A ⟶ A) [IsMonHom p] [IsMonHom q] [IsMonHom f] [IsMonHom f']
    (hpq : q ≫ p = mulA A g) (hqp : p ≫ q = mulA A g) (cp : p ≫ f' = f' ≫ p) (cq : q ≫ f' = f' ≫ q) (hr : RosatiAdj A L.L f f')
    {T : Over S} (ok : (T ⟶ A) → Prop) (hf : ∀ x, ok x → x ≫ f = 1) (hg : ∀ x, ok x → x ≫ f' = x)
    (hk : ∀ x, ok x → x ^ (M ^ 2) = 1) (hK : ∀ W : ThetaGrp A L.L ((n : ℤ) ^ 2) T, W.pt ^ (n ^ 2) = 1)
    {s : LB.Sec (LPow A L.L 1 T)} {t t₁ b : T ⟶ A} {F : LB.Sec (LPow A L.L ((M : ℤ) ^ 2) T)}
    {hh : LB.Sec (LPow A L.L ((g * n ^ 2 : ℕ) : ℤ) T)} (hb : ok b) (hbq : b ≫ q = 1) (ht : t = (b ≫ p) ^ n * t₁)
    (hF : VtOver L M ok s t F) (hH : MixedOver L p n (g * n ^ 2) ok s t₁ b hh) :
    EndPull L q ((M : ℤ) ^ 2) ((g * n ^ 2 : ℕ) : ℤ) hh F := by
  obtain ⟨_, β, βT, s₁, U, htU, oU, gβ, nβ, cβ, twβ, slU, acU⟩ := hF
  obtain ⟨F₁, α, αT, h₁, Ub, ⟨_, β', βT', s₁', U₁, ht₁, o₁, gβ', nβ', cβ', twβ', sl₁, ac₁⟩, gα, nα, cα, twα, slb, acb⟩ := hH
  obtain rfl := slU.pt_eq
  obtain rfl := sl₁.pt_eq
  obtain rfl := slb.pt_eq
  have := isMonHom_mulA (A := A) n
  have cM : ((M : ℤ) ^ 2) = ((M ^ 2 : ℕ) : ℤ) := by push_cast; rfl
  have cn : ((n : ℤ) ^ 2) = ((n ^ 2 : ℕ) : ℤ) := by push_cast; rfl
  have mul : ∀ {T : Over S} (y : T ⟶ A) (k : ℕ), y ≫ mulA A k = y ^ k := fun y k => by
    rw [mulA, MonObj.comp_pow, Category.comp_id]
  have yqp : ∀ {T : Over S} (y : T ⟶ A), ((y ≫ q) ≫ p) ^ n = y ^ M := fun y => by
    rw [Category.assoc, hpq, mul, ← pow_mul, hM]
  obtain ⟨ga, gga, vga⟩ := exists_gen L.isLB (φ' := ![𝟙 A.left, q.left]) (ε' := ![(M : ℤ) ^ 2, -((g * n ^ 2 : ℕ) : ℤ)])
    (fun V _ h => by
      have e₁ := prod_mulN M (𝟙 A) h
      have e₂ := prod_end q cM rfl (𝟙 A) V h (b := g * n ^ 2)
      simp only [Over.id_left, Category.id_comp] at e₁ e₂
      refine (prod_sum₂ (K := Fin 2) (K' := Fin 2 ⊕ Fin 2) (U := V) _ e₁ (prod_neg _ _ (prod_sum₂ (K := Fin 2) (K' := Fin 2)
        (U := V) _ (prod_end p rfl cn q V h) (prod_mulN n (q ≫ p) h)))).trans (Eq.trans ?_ e₂.symm)
      have := yqp (𝟙 A)
      rw [Category.id_comp] at this
      rw [this]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel) (LB.mulGen L.L _ _ _ _ β (LB.invGen L.L _ _ (LB.mulGen L.L _ _ _ _ (LB.pullGen L.L _ _ α q.left)
        (LB.pullGen L.L _ _ β' (q ≫ p).left))))
    (mulGen_isGen _ _ _ _ _ _ _ gβ (invGen_isGen _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ gα _)
      (pullGen_isGen _ _ _ _ gβ' _))))
  have vga' : ∀ {Z : Scheme.{0}} (r : Z ⟶ A.left) z J, Good L.L z J → val ga r z J =
      val β r z J * (val α (r ≫ q.left) z J * val β' (r ≫ (q ≫ p).left) z J)⁻¹ := fun r z J hJ => by
    rw [vga _ r z J hJ, val_mul hJ, val_inv, val_mul hJ, val_pull hJ, val_pull hJ]
  obtain ⟨gaT, ggaT, vgaT⟩ := exists_gen L.isLB (φ' := ![(snd T A).left, (snd T A ≫ q).left])
    (ε' := ![(M : ℤ) ^ 2, -((g * n ^ 2 : ℕ) : ℤ)]) (fun V _ h => Finset.prod_congr rfl fun i _ => by
      fin_cases i
      · exact congrArg (fun r => h r ^ _) (Category.comp_id _)
      · rfl) (LB.pullGen L.L _ _ ga (snd T A).left) (pullGen_isGen _ _ _ _ gga _)
  refine ⟨ga, gaT, gga, corr_of_val L.isLB fun w I hI => ?_, corr_of_val L.isLB fun w I hI => vgaT _ _ w I hI,
    twist_of_val L.isLB ggaT fun z J hJ => ?_⟩
  · have rp : ∀ k : ℤ, val (rigPow A L.L L.rig k) (𝟙 _) w I =
        val (L := L.L) (φ := fun _ : PUnit => eSec A) (ε := fun _ => 1) L.rig (𝟙 _) w I ^ k := fun k => map_zpow _ _ _
    have b₁ := (val_pull hI _ _ _).symm.trans ((val_corr hI nβ (𝟙 _)).trans ((val_mul hI _ _ _).trans
      (congrArg₂ (· * ·) (rp _) (val_inv _ _))))
    have b₂ := (val_pull hI _ _ _).symm.trans ((val_corr hI nβ' (𝟙 _)).trans ((val_mul hI _ _ _).trans
      (congrArg₂ (· * ·) (rp _) (val_inv _ _))))
    have b₃ := (val_pull hI _ _ _).symm.trans ((val_corr hI nα (𝟙 _)).trans ((val_mul hI _ _ _).trans
      (congrArg₂ (· * ·) (rp _) (rp _))))
    have e : ∀ (r : A ⟶ A) [IsMonHom r], (𝟙 _ ≫ eSec A) ≫ r.left = 𝟙 _ ≫ eSec A := fun r _ =>
      (Category.assoc _ _ _).trans (congrArg (fun x : 𝟙_ (Over S) ⟶ A => 𝟙 _ ≫ x.left) (IsMonHom.one_hom r))
    refine ((val_pull hI _ _ _).trans (vga' _ w I hI)).trans (Eq.trans ?_ ((val_mul hI _ _ _).trans
      (congrArg₂ (· * ·) (rp _) (rp _))).symm)
    rw [e q, e (q ≫ p), b₁, b₂, b₃]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
    module
  have C : IsCub (cubV c (T := T ⊗ A) z J) := isCub_cubV c hJ
  obtain ⟨u, hu, nu⟩ := exists_ros hG hA L.isLB f f' hr
  obtain ⟨-, ws, gws, -⟩ := hsym
  obtain ⟨ν₀, hν₀⟩ := gen_of_iso ((isGen_iff ws).1 gws) (𝟙 A.left)
  have hν := invGen_isGen _ _ _ _ hν₀
  have Fν : ∀ {T : Over S} (y : T ⟶ A) (V : Type) [CommGroup V] (h : (T.left ⟶ A.left) → V),
      ∏ i, h (y.left ≫ (![𝟙 A.left ≫ (GrpObj.inv : A ⟶ A).left, 𝟙 A.left] : Fin 2 → _) i) ^ (-(![1, -1] : Fin 2 → ℤ) i) =
        h y.left * (h y⁻¹.left)⁻¹ := fun y V _ h => by
    rw [Fin.prod_univ_two]
    show h (y.left ≫ 𝟙 _ ≫ _) ^ (-1 : ℤ) * h (y.left ≫ 𝟙 _) ^ (- -1 : ℤ) = _
    rw [Category.id_comp, Category.comp_id, neg_neg, zpow_one, zpow_neg_one, mul_comm]; rfl
  let σ := fst T A
  have pk : ∀ {x : T ⟶ A} {k : ℕ}, x ^ k = 1 → (σ ≫ x) ^ k = 1 := fun h => by rw [← MonObj.comp_pow, h, MonObj.comp_one]
  have k₁ := hK U₁
  have kb : Ub.pt ^ (g * n ^ 2) = 1 := by
    rw [pow_mul, ← mul _ g, ← hpq, ← Category.assoc, hbq, MonObj.one_comp, one_pow]
  let v : T ⟶ A := Ub.pt⁻¹ * (U.pt ≫ q)
  let d : T ⟶ A := U₁.pt⁻¹ * (v ≫ p)
  have vp : (v ≫ p) ^ n = U₁.pt ^ n := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, mul_pow, inv_pow, yqp, htU, ht, inv_mul_cancel_left, ht₁]
  have dn : d ^ n = 1 := by rw [mul_pow, inv_pow, vp, inv_mul_cancel]
  have dn2 : d ^ (n ^ 2) = 1 := by rw [pow_two, pow_mul, dn, one_pow]
  have vk : v ^ (g * n ^ 2) = 1 := by
    rw [pow_mul, ← mul _ g, ← hqp, ← Category.assoc, ← MonObj.pow_comp, pow_two, pow_mul, vp, ← pow_mul, ← pow_two, k₁,
      MonObj.one_comp]
  have vg : v ≫ f' = v := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, hg _ hb, Category.assoc, cq, ← Category.assoc, hg _ oU]
  have dg : d ≫ f' = d := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, hg _ o₁, Category.assoc, cp, ← Category.assoc, vg]
  have dv₁ : n ^ 2 ∣ M ^ 2 := pow_dvd_pow_of_dvd ⟨g, by rw [hM, mul_comm]⟩ 2
  have dv₂ : g * n ^ 2 ∣ M ^ 2 := ⟨g, by rw [hM]; ring⟩
  have pw : ∀ {x : T ⟶ A} {k : ℕ}, x ^ k = 1 → k ∣ M ^ 2 → (σ ≫ x) ^ (M ^ 2) = 1 := fun h ⟨r, hr⟩ => by
    rw [hr, pow_mul, pk h, one_pow]
  obtain ⟨G₁, S₁⟩ := symLift_geo (σ := σ) hJ hG hA _ hν Fν cn sl₁ k₁
  obtain ⟨Gb, Sb⟩ := symLift_geo (σ := σ) hJ hG hA _ hν Fν rfl slb kb
  obtain ⟨GU, SU⟩ := symLift_geo (σ := σ) hJ hG hA _ hν Fν cM slU (hk _ oU)
  have Fβ' : ∀ {T : Over S} (y : T ⟶ A) (V : Type) [CommGroup V] (h : (T.left ⟶ A.left) → V),
      ∏ i, h (y.left ≫ (![𝟙 A.left, (mulA A n).left] : Fin 2 → _) i) ^ (![(n : ℤ) ^ 2, -1] : Fin 2 → ℤ) i =
        h y.left ^ (n ^ 2) * (h (y ≫ mulA A n).left ^ 1)⁻¹ := fun y V _ h => by rw [prod_mulN, mul, pow_one]
  have Gd := IsGeo.pull hJ (σ := σ) (x := d) (mulA A n) (a := 1) (g := 1) (by rw [mul, dn]; exact isGeo_one) β' gβ' Fβ'
  obtain ⟨κ₁, hκ₁⟩ := nu_pull hJ hG hA _ hν Fν (mulA A n) β' gβ' Fβ'
  have Sd := (Th.sym_one (N := M ^ 2) (ν := fun y : T ⊗ A ⟶ A => val (LB.invGen L.L _ _ ν₀) y.left z J ^ 1)).pull (MonoidHom.mk' (· ≫ mulA A n) fun a b => MonObj.mul_comp a b _)
    (fun y => val β' y.left z J) (x := σ ≫ d) (by show (σ ≫ d) ≫ _ = 1; rw [mul, pk dn]) (pw dn2 dv₁) hκ₁
  have i₁ := ros_pow' c hG hA f f' u hu nu hJ (x := σ ≫ d) (m := σ ≫ U₁.pt) (pk dn2) (pk k₁)
    (by rw [Category.assoc, hf _ o₁, MonObj.comp_one])
  rw [Category.assoc, dg] at i₁
  have S₂ := (S₁.of_dvd dv₁).mul Sd (Th.commute_of C (pk k₁) (pk dn2) (G₁.cub hJ c hG hA k₁) (Gd.cub hJ c hG hA dn2) i₁)
  have G₂ := G₁.mul hJ Gd
  rw [show U₁.pt * d = v ≫ p from mul_inv_cancel_left _ _] at G₂
  have G₃ := G₂.pull hJ p α gα (prod_end p rfl cn)
  obtain ⟨κ₂, hκ₂⟩ := nu_pull hJ hG hA _ hν Fν p α gα (prod_end p rfl cn)
  have S₃ := S₂.pull (MonoidHom.mk' (· ≫ p) fun a b => MonObj.mul_comp a b _) (fun y => val α y.left z J) (x := σ ≫ v)
    ((Category.assoc _ _ _).trans G₂.1.symm) (pw vk dv₂) hκ₂
  have i₂ := ros_pow' c hG hA f f' u hu nu hJ (x := σ ≫ v) (m := σ ≫ Ub.pt) (pk vk) (pk kb)
    (by rw [Category.assoc, hf _ hb, MonObj.comp_one])
  rw [Category.assoc, vg] at i₂
  have S₄ := (Sb.of_dvd dv₂).mul S₃ (Th.commute_of C (pk kb) (pk vk) (Gb.cub hJ c hG hA kb) (G₃.cub hJ c hG hA vk) i₂)
  have G₄ := Gb.mul hJ G₃
  rw [show Ub.pt * v = U.pt ≫ q from mul_inv_cancel_left _ _] at G₄
  have G₅ := G₄.pull hJ q ga gga (prod_end q cM rfl)
  obtain ⟨κ₃, hκ₃⟩ := nu_pull hJ hG hA _ hν Fν q ga gga (prod_end q cM rfl)
  have S₅ := S₄.pull (MonoidHom.mk' (· ≫ q) fun a b => MonObj.mul_comp a b _) (fun y => val ga y.left z J) (x := σ ≫ U.pt)
    ((Category.assoc _ _ _).trans G₄.1.symm) (pk (hk _ oU)) hκ₃
  have E := SU.unique (hN.pow (n := 2)) S₅ rfl (fun y => (GU.cub hJ c hG hA (hk _ oU) y).trans
    (((congrArg₂ (· * ·) rfl (eq_inv_mul_of_mul_eq (G₅.cub hJ c hG hA (hk _ oU) y).symm)).trans (_root_.mul_assoc _ _ _).symm)))
  have E₁ := congrArg (fun x => x.f (snd T A)) E
  have i₀ : (lift σ (snd T A)).left = 𝟙 _ := congrArg (fun x => x.left) (lift_fst_snd : lift (fst T A) (snd T A) = 𝟙 _)
  have va : ∀ {m : T ⊗ A ⟶ A} {φ : A ⟶ A} {e : Fin 2 → ℤ} {β₀ : LB.Gen (LB.LinComb L.L ![𝟙 A.left, φ.left] e)}
      {β : LB.Gen (LB.LinComb L.L ![(snd T A).left, m.left] e)}
      (_ : LB.Gen.Corr L.L _ _ _ _ β (LB.pullGen L.L _ _ β₀ (snd T A).left)) (y : T ⊗ A ⟶ A),
      val β (lift σ y).left z J = val β₀ y.left z J := fun h y =>
    (val_corr hJ h _).trans ((val_pull hJ _ _ _).trans (by rw [← Over.comp_left, lift_snd]))
  have mt : ∀ (k : ℕ) (y : T ⊗ A ⟶ A), (lift σ y).left ≫ (mulT A T k).left = (lift σ (y ^ k)).left := fun k y => by
    rw [← Over.comp_left, mulT, comp_lift, lift_fst, MonObj.comp_pow, lift_snd]
  have et : ∀ (r : A ⟶ A) (y : T ⊗ A ⟶ A), (lift σ y).left ≫ (lift (fst T A) (snd T A ≫ r)).left = (lift σ (y ≫ r)).left :=
    fun r y => by rw [← Over.comp_left, comp_lift, lift_fst, lift_snd_assoc]
  have w₁ := twist_val acU (lift σ (snd T A)).left z hJ
  rw [← Over.comp_left, lift_transl, twist_val twβ _ z hJ, mt, va cβ] at w₁
  have w₂ := twist_val acb (lift σ (snd T A ≫ q)).left z hJ
  rw [← Over.comp_left, lift_transl, twist_val twα _ z hJ, et, va cα] at w₂
  have w₃ := twist_val ac₁ (lift σ (((σ ≫ Ub.pt) * (snd T A ≫ q)) ≫ p)).left z hJ
  rw [← Over.comp_left, lift_transl, twist_val twβ' _ z hJ, mt, va cβ'] at w₃
  have pt : ((σ ≫ U₁.pt) * ((σ ≫ Ub.pt) * (snd T A ≫ q)) ≫ p) ^ n = ((σ ≫ U.pt) * snd T A) ^ M := by
    have cpw : ∀ (x : T ⟶ A) (k : ℕ), (σ ≫ x) ^ k = σ ≫ x ^ k := fun x k => by rw [MonObj.comp_pow]
    rw [MonObj.mul_comp, mul_pow, mul_pow, mul_pow, yqp, Category.assoc, cpw, cpw, cpw, htU, ht, ht₁, MonObj.comp_mul,
      ← _root_.mul_assoc, mul_comm (σ ≫ t₁)]
  rw [w₃, pt] at w₂
  rw [← i₀, et, w₁, w₂, vgaT _ _ z J hJ, val_pull hJ, ← Over.comp_left, lift_snd]
  simp only [← _root_.mul_assoc, ← Units.val_mul]
  refine congrArg₂ (· * ·) (congrArg Units.val ?_) rfl
  have e₁ : (snd T A ≫ q) * (σ ≫ Ub.pt) * (σ ≫ v) = (snd T A * (σ ≫ U.pt)) ≫ q := by
    rw [_root_.mul_assoc, ← MonObj.comp_mul, mul_inv_cancel_left, MonObj.mul_comp, Category.assoc]
  have e₂ : ((snd T A ≫ q) * (σ ≫ Ub.pt)) ≫ p * (σ ≫ U₁.pt) * (σ ≫ d) = ((snd T A * (σ ≫ U.pt)) ≫ q) ≫ p := by
    rw [_root_.mul_assoc, ← MonObj.comp_mul, mul_inv_cancel_left, ← Category.assoc, ← MonObj.mul_comp, e₁]
  have g₁ := vga' (snd T A * (σ ≫ U.pt)).left z J hJ
  rw [← Over.comp_left, ← Over.comp_left, ← Category.assoc] at g₁
  simp only [Th.pull, Th.mul_f, MonoidHom.mk'_apply, e₁, e₂, g₁] at E₁
  rw [mul_comm (σ ≫ U.pt), mul_comm (σ ≫ U₁.pt), mul_comm (σ ≫ Ub.pt)]
  refine (congrArg (· * _) E₁).trans (Additive.ofMul.injective ?_)
  have o : ∀ y, (1 : Th (T ⊗ A ⟶ A) ((T ⊗ A).left.presheaf.stalk z)ˣ).f y = 1 := fun _ => rfl
  simp only [o, ofMul_mul, ofMul_inv, ofMul_one]
  abel
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
