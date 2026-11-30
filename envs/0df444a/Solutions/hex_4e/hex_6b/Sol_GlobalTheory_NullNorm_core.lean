-- Prove2me | solution 1 for GlobalTheory.NullNorm.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:21:53.397127+00:00
-- url     : https://prove2.me/submissions/6d51f7d6-6dc7-468b-b9f8-8c51379235dc

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormGenEqConstMul
import Definitions.hex_07.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormNullValEqNormTheta
import Theorems.hex_e7.hex_9c.Thm_GlobalTheory_NullNorm_mem_iff
import Theorems.hex_a6.hex_7c.Thm_GlobalTheory_NullNorm_ev_gs
import Theorems.hex_dc.hex_32.Thm_GlobalTheory_NullNorm_ev_gm
import Theorems.hex_50.hex_30.Thm_GlobalTheory_NullNorm_nv_apply
import Theorems.hex_14.hex_d6.Thm_GlobalTheory_NullNorm_nv_zpow
import Theorems.hex_e7.hex_2f.Thm_GlobalTheory_NullNorm_value_val
import Theorems.hex_d6.hex_34.Thm_GlobalTheory_NullNorm_val_rigT
import Theorems.hex_20.hex_87.Thm_GlobalTheory_NullNorm_val_norm
import Theorems.hex_39.hex_05.Thm_GlobalTheory_NullNorm_tele
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__id_top_2b98de8ae8d0
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_99.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sym_val
import Theorems.hex_6f.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_translPt_eq
import Theorems.hex_d1.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.NullNorm
namespace GlobalTheory.NullNorm
theorem _root_.solution {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] (L : RigLB A) (x : Sp ℂ ⟶ S)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ex : V → (Over.mk x ⟶ A))
    (hadd : ∀ z w, ex (z + w) = ex z * ex w) (ν : L.L.ι → V → ℝ)
    (hpos : ∀ j z, ⊤ ≤ (ex z).left ⁻¹ᵁ L.L.U j → 0 < ν j z)
    (h0 : ∀ j, ⊤ ≤ (ex 0).left ⁻¹ᵁ L.L.U j →
      ν j 0 = ‖valAt' x ((L.L.pull (eSec A)).U (fun _ => j)) (L.rig.s (fun _ => j)).val‖)
    (hper : ∀ j a, ex a = 1 → ⊤ ≤ (ex 0).left ⁻¹ᵁ L.L.U j → ν j a = ν j 0)
    (hiso : ∀ (m : Fin 2 → ((Over.mk x ⊗ A).left ⟶ A.left)) (ε n : Fin 2 → ℤ) (a : Fin 2 → V)
      (α : LB.Gen (LB.LinComb L.L m ε)), α.IsGen → ∑ k, ε k * n k ^ 2 = 0 →
      (∀ k z, (Out.ptSecT A (ex z)).left ≫ m k = (ex ((n k : ℂ) • z + a k)).left) →
      ∃ C : ℝ, 0 < C ∧ ∀ (z : V) (j : Fin 2 → L.L.ι), (∀ k, ⊤ ≤ (ex ((n k : ℂ) • z + a k)).left ⁻¹ᵁ L.L.U (j k)) →
        ‖valAt' (Out.ptSecT A (ex z)).left ((LB.LinComb L.L m ε).U j) (α.s j).val‖ =
          C * ∏ k, ν (j k) ((n k : ℂ) • z + a k) ^ ε k)
    {N : ℕ} (hN : N ≠ 0) (s : LB.Sec (Out.LPow A L.L 1 (Over.mk x))) (t : V → ℝ)
    (hs : ∀ j z, ⊤ ≤ (ex z).left ⁻¹ᵁ L.L.U j →
      ‖valAt' (Out.ptSecT A (ex z)).left ((Out.LPow A L.L 1 (Over.mk x)).U (fun _ => j)) (s.f (fun _ => j))‖ =
        t z * ν j z)
    (z : V) (hz : ex z ^ (N ^ 2) = 1) (w : ℂ) (F : LB.Sec (Out.LPow A L.L ((N : ℤ) ^ 2) (Over.mk x)))
    (hF : IsVtOver A L N (fun q => q = ex z) s (ex z ^ N) F)
    (hw : Out.IsValueAt A L.L ((N : ℤ) ^ 2) F 1 (Out.rigT A L.L L.rig (Over.mk x) ((N : ℤ) ^ 2)) (toΓ ℂ w)) :
    ‖w‖ = t ((N : ℂ) • z) := by
  obtain ⟨_, α₀, α, s₁, U, -, rfl, g₀, n₀, cα, tw, sl, ac⟩ := hF
  have hU := sl.pt_eq
  choose J hJ using fun χ : Sp ℂ ⟶ A.left => exists_chart L.isLB (χ cpt)
  replace hJ : Good L.L cpt J := hJ
  have e0 : ex 0 = 1 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact mul_eq_left.1 this.symm
  have en : ∀ (n : ℕ) (v : V), ex ((n : ℂ) • v) = ex v ^ n := fun n v => by
    induction n with
    | zero => rw [Nat.cast_zero, zero_smul, pow_zero, e0]
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, hadd, ih, pow_succ]
  have ch : ∀ v, ⊤ ≤ (ex v).left ⁻¹ᵁ L.L.U (J (ex v).left) := fun v => (mem_iff _ _).1 (hJ _)
  obtain ⟨n, hn⟩ : ∃ n : V → ℝ, ∀ v, n v = ν (J (ex v).left) v := ⟨_, fun _ => rfl⟩
  have np : ∀ v, 0 < n v := fun v => by rw [hn]; exact hpos _ _ (ch v)
  have iso : ∀ (m : Fin 2 → ((Over.mk x ⊗ A).left ⟶ A.left)) (ε : Fin 2 → ℤ) (b : ℕ) (a : V)
      (α : LB.Gen (LB.LinComb L.L m ε)), α.IsGen → ε 0 + ε 1 * (b : ℤ) ^ 2 = 0 →
      (∀ v, (lift (𝟙 _) (ex v)).left ≫ m 0 = (ex v).left) →
      (∀ v, (lift (𝟙 _) (ex v)).left ≫ m 1 = (ex ((b : ℂ) • v + a)).left) →
      ∃ C : ℝ, 0 < C ∧ ∀ v : V, nv (val α (lift (𝟙 _) (ex v)).left cpt J) =
        C * (n v ^ ε 0 * n ((b : ℂ) • v + a) ^ ε 1) := fun m ε b a α hα hε h₀ h₁ => by
    have hm : ∀ k v, (Out.ptSecT A (ex v)).left ≫ m k =
        (ex ((((![1, (b : ℤ)] : Fin 2 → ℤ) k : ℤ) : ℂ) • v + (![0, a] : Fin 2 → V) k)).left := fun k v => by
      fin_cases k
      · exact (h₀ v).trans (by simp)
      · exact (h₁ v).trans (by simp)
    obtain ⟨C, hC, H⟩ := hiso m ε ![1, b] ![0, a] α hα (by simpa [Fin.sum_univ_two] using hε) hm
    refine ⟨C, hC, fun v => ?_⟩
    have := H v (fun k => J ((Out.ptSecT A (ex v)).left ≫ m k)) (fun k => by rw [hm]; exact ch _)
    refine (congrArg norm (ev_gm _ _ (hJ.mem m _) _)).trans (this.trans ?_)
    simp only [hm, ← hn]
    simp [Fin.prod_univ_two]
  have sn : ∀ y : Over.mk x ⟶ A, (lift (𝟙 _) y).left ≫ (snd (Over.mk x) A).left = y.left := fun y => by
    rw [← Over.comp_left, lift_snd]
  have o1 : (1 : Over.mk x ⟶ A).left = x ≫ eSec A := rfl
  have n0 : nv (val L.rig x cpt J) = n 0 := by
    rw [hn, h0 _ (ch 0), e0, o1]
    exact congrArg norm (ev_gm _ _ (hJ.mem (fun _ : PUnit => eSec A) x) _)
  obtain ⟨C₁, -, H₁⟩ := iso _ _ N 0 (LB.pullGen L.L _ _ α₀ (snd (Over.mk x) A).left)
    (DVR.pullGen_isGen _ _ _ _ g₀ _) (by simp) (fun v => by
      rw [← Category.assoc, sn]; exact Category.comp_id _) (fun v => by
      rw [add_zero, en, ← Category.assoc, sn]
      show (ex v ≫ 𝟙 A ^ N).left = _
      rw [MonObj.comp_pow, Category.comp_id])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at H₁
  have c₁ : C₁ = 1 := by
    have := H₁ 0
    rw [val_pull hJ, sn, e0, o1, val_norm n₀ x cpt hJ, map_mul, nv_zpow, ← zpow_neg_one, nv_zpow, n0, smul_zero] at this
    exact (mul_eq_right₀ (mul_pos (zpow_pos (np 0) _) (zpow_pos (np 0) _)).ne').1 this.symm
  obtain ⟨C₂, hC₂, H₂⟩ := iso ![(snd (Over.mk x) A).left, (Out.translPt A U.pt).left] _ 1 z U.φ U.isGen (by simp)
    (fun v => sn _) (fun v => by
      show (lift (𝟙 _) (ex v) ≫ Out.translPt A U.pt).left = _
      rw [translPt_eq, MonObj.comp_mul, lift_fst_assoc, lift_snd, Category.id_comp, hU, Nat.cast_one, one_smul, hadd,
        mul_comm])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_smul] at H₂
  have c₂ : C₂ = 1 := by
    obtain ⟨_, -, sv⟩ := sym_val sl
    have p := congrArg nv (sv (𝟙 (Over.mk x)) (z := cpt) hJ).1
    rw [map_prod, map_one] at p
    have q : ∀ j : ℕ, (𝟙 (Over.mk x) ≫ U.pt) ^ j = ex ((j : ℂ) • z) := fun j => by rw [Category.id_comp, hU, en]
    have q' : ∀ j : ℕ, (j : ℂ) • z + z = ((j + 1 : ℕ) : ℂ) • z := fun j => by rw [Nat.cast_succ, add_smul, one_smul]
    simp only [q, H₂, q'] at p
    have hk : ex (((N ^ 2 : ℕ) : ℂ) • z) = 1 := by rw [en, hz]
    have nk : n (((N ^ 2 : ℕ) : ℂ) • z) = n 0 := by
      rw [hn, hn, hper _ _ hk (by rw [hk, ← e0]; exact ch 0), hk, e0]
    rw [Finset.prod_mul_distrib, tele (fun j => n ((j : ℂ) • z)) (fun _ => np _), nk, Nat.cast_zero, zero_smul,
      zpow_neg, mul_inv_cancel₀ (zpow_pos (np 0) _).ne', _root_.mul_one, Finset.prod_const, Finset.card_range] at p
    exact (pow_eq_one_iff_of_nonneg hC₂.le (pow_ne_zero 2 hN)).1 p
  have mt : (lift (𝟙 _) (ex z)).left ≫ (Out.mulT A (Over.mk x) N).left = (lift (𝟙 _) (ex ((N : ℂ) • z))).left := by
    rw [← Over.comp_left, Out.mulT, comp_lift, lift_fst, MonObj.comp_pow, lift_snd, en]
  have tr : (lift (𝟙 _) (ex 0)).left ≫ (Out.translT A U.pt).left = (lift (𝟙 (Over.mk x)) (ex z)).left := by
    rw [← Over.comp_left, lift_transl, Category.id_comp, hU, e0, _root_.mul_one]
  have w₁ := twist_val ac (lift (𝟙 _) (ex 0)).left cpt hJ
  have w₂ := twist_val tw (lift (𝟙 _) (ex z)).left cpt hJ
  rw [mt, val_corr hJ cα] at w₂
  rw [tr, w₂] at w₁
  have w₃ := (value_val hw (𝟙 _) cpt hJ).symm.trans ((by rw [Category.id_comp, e0]; rfl : _ = _).trans w₁)
  have r₀ := val_rigT L.rig (Over.mk x) ((N : ℤ) ^ 2) (𝟙 _) cpt hJ
  have w₄ := congrArg (fun q => ‖ev q‖) ((congrArg₂ (· * ·) rfl (congrArg Units.val r₀.symm)).trans w₃)
  simp only [map_mul, norm_mul, ← nv_apply] at w₄
  have a₁ : ev (gs (𝟙 (Sp ℂ)) cpt ⊤ (toΓ ℂ w)) = w := (ev_gs (𝟙 (Sp ℂ)) ⊤ trivial _).trans (valAt'_id_top w)
  have a₂ : ‖ev (sval (L := L.L) (φ := fun _ : Fin 1 => (snd (Over.mk x) A).left) (ε := fun _ => 1) s
      (lift (𝟙 _) (ex ((N : ℂ) • z))).left cpt J)‖ = t ((N : ℂ) • z) * n ((N : ℂ) • z) := by
    rw [hn, ← hs _ _ (ch _)]
    refine congrArg norm ((congrArg ev (sval_of (L := L.L) (φ := fun _ : Fin 1 => (snd (Over.mk x) A).left)
      (ε := fun _ => 1) s _ cpt J (fun _ => J (ex ((N : ℂ) • z)).left) (fun _ => congrArg J (sn _)))).trans
      (ev_gs _ _ ?_ _))
    have := hJ.mem (fun _ : Fin 1 => (snd (Over.mk x) A).left) (lift (𝟙 _) (ex ((N : ℂ) • z))).left
    simpa only [sn] using this
  have a₃ : nv (val L.rig (𝟙 (Sp ℂ) ≫ x) cpt J ^ (N : ℤ) ^ 2) = n 0 ^ (N : ℤ) ^ 2 := by
    rw [nv_zpow, Category.id_comp, n0]
  have w₅ : ‖w‖ * n 0 ^ (N : ℤ) ^ 2 = C₂ * (n 0 ^ (N : ℤ) ^ 2 * n (0 + z) ^ (-(N : ℤ) ^ 2)) *
      (C₁ * (n z ^ (N : ℤ) ^ 2 * n ((N : ℂ) • z) ^ (-1 : ℤ)) * (t ((N : ℂ) • z) * n ((N : ℂ) • z))) := by
    rw [← H₁, ← H₂, ← a₂, ← a₃, ← a₁]
    exact w₄
  rw [c₁, c₂, zero_add, zpow_neg, zpow_neg_one] at w₅
  have b₁ := (zpow_pos (np 0) ((N : ℤ) ^ 2)).ne'
  have b₂ := (zpow_pos (np z) ((N : ℤ) ^ 2)).ne'
  have b₃ := (np ((N : ℂ) • z)).ne'
  apply mul_right_cancel₀ b₁
  rw [w₅]
  field_simp
end GlobalTheory.NullNorm
