-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.vtOver_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:10:03.195626+00:00
-- url     : https://prove2.me/submissions/c58b650d-804a-4dc9-8fd1-925416e90f58

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Theorems.hex_0b.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cubN_right
import Theorems.hex_79.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_const
import Theorems.hex_62.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ratio_const
import Theorems.hex_d7.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_two
import Theorems.hex_6f.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_translPt_eq
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_12.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_theta
import Theorems.hex_dc.hex_bf.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_pow__77614fd0cfe1
import Theorems.hex_d1.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_val
import Theorems.hex_99.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sym_val
import Theorems.hex_b8.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_mulN
import Theorems.hex_b0.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_pm
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_fb.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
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
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
include c
set_option maxHeartbeats 1600000
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hsym : L.IsSymmetric) {N : ℕ} (hN : Odd N) (f g : A ⟶ A)
    [IsMonHom f] [IsMonHom g] (hr : RosatiAdj A L.L f g) {T : Over S} (ok : (T ⟶ A) → Prop)
    (hf : ∀ x, ok x → x ≫ f = 1) (hg : ∀ x, ok x → x ≫ g = x) (hk : ∀ x, ok x → x ^ (N ^ 2) = 1)
    {s : LB.Sec (LPow A L.L 1 T)} {t : T ⟶ A} {F F' : LB.Sec (LPow A L.L ((N : ℤ) ^ 2) T)} (h : VtOver L N ok s t F)
    (h' : VtOver L N ok s t F') : F = F' := by
  obtain ⟨_, α₀, α, s₁, U, ht, o, g₀, n₀, cα, tw, sl, ac⟩ := h
  obtain ⟨_, α₀', α', s₁', U', ht', o', g₀', n₀', cα', tw', sl', ac'⟩ := h'
  obtain rfl := sl.pt_eq
  obtain rfl := sl'.pt_eq
  obtain ⟨u, hu, nu⟩ := exists_ros hG hA L.isLB f g hr
  obtain ⟨ν', hν', sv'⟩ := sym_val sl
  obtain ⟨ν, hν, sv⟩ := sym_val sl'
  obtain ⟨-, ws, gws, -⟩ := hsym
  obtain ⟨ν₁, hν₁⟩ := gen_of_iso ((isGen_iff ws).1 gws) (𝟙 A.left)
  have ext : ∀ j, F.f j = F'.f j := sec_ext_val (L := L.L) (φ := fun _ : Fin 1 => (snd T A).left) L.isLB fun z J hJ => by
    have C : IsCub (cubV c (T := T ⊗ A) z J) := isCub_cubV c hJ
    let σ := fst T A
    let D : T ⟶ A := U'.pt⁻¹ * U.pt
    have hD : U.pt = U'.pt * D := (mul_inv_cancel_left _ _).symm
    have DN : D ^ N = 1 := by rw [mul_pow, inv_pow, ht, ht', inv_mul_cancel]
    have Dk : D ^ (N ^ 2) = 1 := by rw [pow_two, pow_mul, DN, one_pow]
    have Dg : D ≫ g = D := by rw [MonObj.mul_comp, GrpObj.inv_comp, hg _ o, hg _ o']
    have pk : ∀ {x : T ⟶ A} {n : ℕ}, x ^ n = 1 → (σ ≫ x) ^ n = 1 := fun h => by rw [← MonObj.comp_pow, h, MonObj.comp_one]
    have e₀ : σ ≫ U.pt = (σ ≫ U'.pt) * (σ ≫ D) := by rw [hD, MonObj.comp_mul]
    have bb : ∀ y : T ⊗ A ⟶ A, val α₀' y.left z J = val α₀ y.left z J := fun y =>
      gen_unique L.isLB A.hom (eSec A) (Over.w η[A]) (hG _ _ hA).2 g₀' g₀ (fun w I hI => by
        have a := val_corr hI n₀' (𝟙 _)
        have b := val_corr hI n₀ (𝟙 _)
        rw [val_pull hI, Category.id_comp] at a b
        exact a.trans b.symm) _ _ z J hJ
    have vp : ∀ (m : T ⊗ A ⟶ A) (y : T ⊗ A ⟶ A), val (LB.pullGen L.L _ _ α₀ m.left) (lift σ y).left z J =
        val α₀ (lift σ y ≫ m).left z J := fun m y => val_pull hJ _ _ _
    have tp : ∀ (x : T ⟶ A) (y : T ⊗ A ⟶ A), lift σ y ≫ translPt A x = y * (σ ≫ x) := fun x y => by
      rw [translPt_eq, MonObj.comp_mul, lift_fst_assoc, lift_snd, mul_comm]
    have hc := fun y => ratio_const hG hA L.isLB (fun V _ k => by
        refine (prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := V) _ (prod_pm N _ _ k) (prod_mulN N (translPt A U'.pt) k)).trans
          (Eq.trans ?_ (prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := V) _ (prod_pm N _ _ k) (prod_mulN N (translPt A U.pt) k)).symm)
        have : translPt A U'.pt ^ N = translPt A U.pt ^ N := by
          rw [translPt_eq, translPt_eq, mul_pow, mul_pow, ← MonObj.comp_pow, ← MonObj.comp_pow, ht, ht']
        rw [this]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel) (mulGen_isGen _ _ _ _ _ _ _ U.isGen (pullGen_isGen _ _ _ _ g₀ (translPt A U.pt).left))
      (mulGen_isGen _ _ _ _ _ _ _ U'.isGen (pullGen_isGen _ _ _ _ g₀ (translPt A U'.pt).left)) σ y hJ
    have evU : ∀ (W : ThetaGrp A L.L ((N : ℤ) ^ 2) T) (y : T ⊗ A ⟶ A), val (LB.mulGen L.L ![(snd T A).left, (translPt A W.pt).left]
        ![(N : ℤ) ^ 2, -(N : ℤ) ^ 2] _ _ W.φ (LB.pullGen L.L _ _ α₀ (translPt A W.pt).left)) (lift σ y).left z J =
        val (L := L.L) (φ := ![(snd T A).left, (translPt A W.pt).left]) (ε := ![(N : ℤ) ^ 2, -(N : ℤ) ^ 2]) W.φ
          (lift σ y).left z J * val α₀ (y * (σ ≫ W.pt)).left z J := fun W y =>
      (val_mul hJ _ _ _).trans (congrArg₂ (· * ·) rfl ((vp _ y).trans (by rw [tp])))
    have hc := fun y => (congrArg₂ (· * ·) (evU U y) (evU U' 1)).symm.trans ((hc y).trans
      (congrArg₂ (· * ·) (evU U' y) (evU U 1)))
    have vφ := fun y => val_theta c hG hA (hk _ o') (φ := ![(snd T A).left, (translPt A U'.pt).left]) U'.φ U'.isGen
      (fun V _ k => prod_pm N _ _ k) σ y hJ
    have vδ := fun y => val_theta c hG hA Dk (LB.mulGen L.L _ _ _ _ (LB.pullGen L.L _ _ α₀ (snd T A).left)
      (LB.invGen L.L _ _ (LB.pullGen L.L _ _ α₀ (translPt A D).left)))
      (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ g₀ _) (invGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ g₀ _)))
      (fun V _ k => by
        refine (prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := V) _ (prod_mulN N (snd T A) k)
          (prod_neg _ _ (prod_mulN N (translPt A D) k))).trans ?_
        rw [translPt_eq, mul_pow, ← MonObj.comp_pow, DN, MonObj.comp_one, _root_.one_mul]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel) σ y hJ
    have evD : ∀ y : T ⊗ A ⟶ A, val (LB.mulGen L.L _ _ _ _ (LB.pullGen L.L _ _ α₀ (snd T A).left)
        (LB.invGen L.L _ _ (LB.pullGen L.L _ _ α₀ (translPt A D).left))) (lift σ y).left z J =
        val α₀ y.left z J * (val α₀ (y * (σ ≫ D)).left z J)⁻¹ := fun y =>
      (val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((vp _ y).trans (by rw [lift_snd]))
        ((val_inv _ _).trans (congrArg (·⁻¹) ((vp _ y).trans (by rw [tp])))))
    have vδ := fun y => (evD y).symm.trans (vδ y)
    have iso := ros_pow' c hG hA f g u hu nu hJ (x := σ ≫ D) (m := σ ≫ U'.pt) (pk Dk) (pk (hk _ o'))
      (by rw [Category.assoc, hf _ o', MonObj.comp_one])
    rw [Category.assoc, Dg] at iso
    have hn := fun y => ratio_const hG hA L.isLB (φ := ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left])
      (fun _ _ _ => rfl) hν' hν σ y hJ
    have hκ := fun y => ratio_const hG hA L.isLB (fun V _ k => by
        refine (prod_two (𝟙 _) ((snd T A ^ N)⁻¹) (snd T A ^ N) 1 (-1) k |> fun p => Eq.trans ?_ (p.trans ?_))
        · refine Finset.prod_congr rfl fun i _ => congrArg (fun q => k q ^ _) ?_
          fin_cases i
          · exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.id_comp _).symm
          · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · refine Eq.trans ?_ (prod_sum₂ (K := Fin 2 ⊕ Fin 2) (K' := Fin 2) (U := V) _
            (prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := V) _ (prod_mulN N (snd T A) k) (prod_neg _ _ (prod_mulN N (snd T A)⁻¹ k)))
            (prod_neg _ _ (prod_pm N (snd T A) (snd T A)⁻¹ k))).symm
          rw [Category.id_comp, Category.id_comp, inv_pow]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_inv, ofMul_zpow, one_zsmul, neg_zsmul]
          abel)
      (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ g₀ (snd T A).left)
        (invGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ g₀ (snd T A)⁻¹.left)))
        (invGen_isGen L.L ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left] _ ν hν))
      (pullGen_isGen _ _ _ _ hν₁ (snd T A ^ N).left) σ y hJ
    have evK : ∀ y : T ⊗ A ⟶ A, val (LB.mulGen L.L _ _ _ _ (LB.mulGen L.L _ _ _ _ (LB.pullGen L.L _ _ α₀ (snd T A).left)
        (LB.invGen L.L _ _ (LB.pullGen L.L _ _ α₀ (snd T A)⁻¹.left)))
        (LB.invGen L.L ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left] ![(N : ℤ) ^ 2, -(N : ℤ) ^ 2] ν))
        (lift σ y).left z J = val α₀ y.left z J * (val α₀ y⁻¹.left z J)⁻¹ *
          (val (L := L.L) (φ := ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left])
            (ε := ![(N : ℤ) ^ 2, -(N : ℤ) ^ 2]) ν (lift σ y).left z J)⁻¹ := fun y =>
      (val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
        ((vp _ y).trans (by rw [lift_snd])) ((val_inv _ _).trans (congrArg (·⁻¹) ((vp _ y).trans
          (by rw [GrpObj.comp_inv, lift_snd])))))) (val_inv _ _))
    have evN : ∀ y : T ⊗ A ⟶ A, val (LB.pullGen L.L _ _ ν₁ (snd T A ^ N).left) (lift σ y).left z J =
        val ν₁ (y ^ N).left z J := fun y => by rw [val_pull hJ, ← Over.comp_left, MonObj.comp_pow, lift_snd]
    have hκ := fun y => (congrArg₂ (· * ·) (evK y) rfl).symm.trans ((hκ y).trans (congrArg₂ (· * ·) (evN y) rfl))
    obtain ⟨p', q'⟩ := sv' σ hJ
    obtain ⟨p, q⟩ := sv σ hJ
    rw [e₀] at p' q' hc
    have c1 := lift_const (hN.pow (n := 2)) (pk (hk _ o')) (pk Dk)
      (fun y => val (L := L.L) (φ := ![(snd T A).left, (translPt A U.pt).left]) U.φ (lift σ y).left z J)
      (fun y => val (L := L.L) (φ := ![(snd T A).left, (translPt A U'.pt).left]) U'.φ (lift σ y).left z J)
      (fun y => val α₀ y.left z J)
      (fun y => val (L := L.L) (φ := ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left]) ν' (lift σ y).left z J)
      (fun y => val (L := L.L) (φ := ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left]) ν (lift σ y).left z J)
      (fun y => val α₀ y.left z J * (val α₀ y⁻¹.left z J)⁻¹ *
        (val (L := L.L) (φ := ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left]) ν (lift σ y).left z J)⁻¹) _ _
      (fun y => by
        have a₁ := vδ y
        have a₂ := vδ (y * (σ ≫ U'.pt))
        have a₃ := cubN_right C (pk (hk _ o')) y (σ ≫ D)
        have a₄ := cubN_right C (pk Dk) y (σ ≫ U'.pt)
        rw [C.s01, C.s12, C.s01] at a₄
        rw [mul_right_comm y] at a₂
        rw [vφ (y * (σ ≫ D)), vφ y]
        apply Additive.ofMul.injective
        have E := fun {p q : ((T ⊗ A).left.presheaf.stalk z)ˣ} (e : p = q) => congrArg Additive.ofMul e
        have b₁ := E a₁; have b₂ := E a₂; have b₃ := E a₃; have b₄ := E a₄; have b₅ := E iso
        simp only [ofMul_mul, ofMul_inv] at b₁ b₂ b₃ b₄ b₅ ⊢
        linear_combination (norm := abel) b₁ - b₂ + b₃ - b₄ + b₅)
      (fun y => (eq_mul_inv_of_mul_eq (hc y)).trans ((_root_.mul_assoc _ _ _).trans (mul_comm _ _))) p' p q' q
      (fun y => (eq_mul_inv_of_mul_eq (hn y)).trans ((_root_.mul_assoc _ _ _).trans (mul_comm _ _)))
      (fun y => by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel)
      (by
        have a₁ := hκ ((σ ≫ U'.pt) * (σ ≫ D))⁻¹
        have a₂ := hκ (σ ≫ U'.pt)⁻¹
        rw [inv_pow, mul_pow, pk DN, _root_.mul_one] at a₁
        rw [inv_pow] at a₂
        exact mul_right_cancel (a₁.trans a₂.symm))
    have fin := hc (snd T A)
    rw [mul_inv_eq_one.1 c1] at fin
    have fin' := mul_right_cancel fin
    have i₁ : (lift σ (snd T A)).left = 𝟙 _ := congrArg (fun q => q.left) (lift_fst_snd : lift (fst T A) (snd T A) = 𝟙 _)
    have va : ∀ {β₀ β} (_ : LB.Gen.Corr L.L _ _ _ _ β (LB.pullGen L.L _ _ β₀ (snd T A).left)) (y : T ⊗ A ⟶ A),
        val (L := L.L) (φ := ![(snd T A).left, (snd T A ^ N).left]) (ε := ![(N : ℤ) ^ 2, -1]) β (lift σ y).left z J =
          val (L := L.L) (φ := ![𝟙 A.left, (mulA A N).left]) (ε := ![(N : ℤ) ^ 2, -1]) β₀ y.left z J := fun h y =>
      (val_corr hJ h _).trans ((val_pull hJ _ _ _).trans (by rw [← Over.comp_left, lift_snd]))
    have mt : ∀ y : T ⊗ A ⟶ A, (lift σ y).left ≫ (mulT A T N).left = (lift σ (y ^ N)).left := fun y => by
      rw [← Over.comp_left, mulT, comp_lift, lift_fst, MonObj.comp_pow, lift_snd]
    have w₁ := twist_val ac (lift σ (snd T A)).left z hJ
    have w₂ := twist_val ac' (lift σ (snd T A)).left z hJ
    rw [← Over.comp_left, lift_transl, twist_val tw _ z hJ, mt, mul_comm (σ ≫ _), mul_pow, ← MonObj.comp_pow, ht] at w₁
    rw [← Over.comp_left, lift_transl, twist_val tw' _ z hJ, mt, mul_comm (σ ≫ _), mul_pow, ← MonObj.comp_pow, ht'] at w₂
    rw [← i₁]
    refine w₁.trans (Eq.trans ?_ w₂.symm)
    rw [← _root_.mul_assoc, ← _root_.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    refine congrArg₂ (· * ·) (congrArg Units.val ?_) rfl
    refine (congrArg₂ (· * ·) rfl ((va cα _).trans (by rw [e₀]))).trans (fin'.trans (congrArg₂ (· * ·) rfl ?_))
    exact ((va cα' _).trans (bb _)).symm
  cases F; cases F'; congr; exact funext ext
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
