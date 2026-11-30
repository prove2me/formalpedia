-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_proof_7578e5f054a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:41:40.443795+00:00
-- url     : https://prove2.me/submissions/ed7b41c6-60de-45b9-ac44-5692489d46dc

import Mathlib
import Definitions.hex_74.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormMax
import Definitions.hex_2a.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPullback
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ad.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedG
import Definitions.hex_2a.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormMax
import Theorems.hex_78.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_isMultiHomog_mul_88c2826f5004
import Theorems.hex_a7.hex_18.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_isMultiHomog_pow_bc7c0fe77b74
import Theorems.hex_46.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_comparison_e3f19cfa3cc0
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_00.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_secOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
theorem _root_.solution (h : FibreNormPullback.Statement) : FibreNormMax.Statement := by
  intro K _ ι _ Ω _ y D a e L hV hB he hL hL0
  classical
  have hP : IsMultiHomogIdeal (mCoordIdeal y) := hV.2.1.2.1

  have hrel : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := fun k => by
    obtain ⟨i, hi⟩ := hV.2.1.2.2 k
    refine ⟨i, fun h0 => hi ?_⟩
    simp [mCoordIdeal, mConeMap, RingHom.mem_ker, h0]
  choose i hi using hrel
  let q : ℕ := ∑ k, (a k).toNat
  let b : K → ℕ := fun k => ((q * e k : ℤ) - a k).toNat
  have hb : ∀ k, (b k : ℤ) = q * e k - a k := fun k => by
    have h1 : a k ≤ (a k).toNat := Int.self_le_toNat _
    have h2 : (a k).toNat ≤ q :=
      Finset.single_le_sum (f := fun k => (a k).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h3 : q ≤ q * e k := Nat.le_mul_of_pos_right q (he k)
    have h4 : ((a k).toNat : ℤ) ≤ ((q * e k : ℕ) : ℤ) := by exact_mod_cast h2.trans h3
    push_cast at h4
    exact Int.toNat_of_nonneg (by linarith)
  let W : MRing ι := secOf i b
  have hWy : aeval y W = ∏ k, y ⟨k, i k⟩ ^ b k := by simp [W, secOf]
  have hWy0 : aeval y W ≠ 0 := by
    rw [hWy]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hi k)
  obtain ⟨n, M₀, hn, hM₀, hF⟩ := h K ι Ω y D e L q hV hB he hL hL0
  obtain ⟨C, hC, hCz⟩ := exists_comparison hP e L hL hL0 a q b hb i
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC
  have hM₀0 : (0 : ℝ) ≤ M₀ := zero_le_one.trans hM₀
  refine ⟨n, n * q, M₀ * C ^ n, hn, one_le_mul_of_one_le_of_one_le hM₀ (one_le_pow₀ hC), ?_⟩
  intro τ u hu hu0

  have hs : u * aeval y W ^ τ ∈ chartLatNm y (fun k => ((q * e k : ℕ) : ℤ)) τ := by
    intro c hc
    have hgen : ∀ k, y ⟨k, i k⟩ / y ⟨k, c k⟩ ∈ chartRingZ y c := fun k => by
      show y ⟨k, i k⟩ / y ⟨k, c k⟩ ∈ Algebra.adjoin ℤ (Set.range fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩)
      exact Algebra.subset_adjoin ⟨⟨k, i k⟩, rfl⟩
    have hr : (∏ k, (y ⟨k, i k⟩ / y ⟨k, c k⟩) ^ b k) ^ τ ∈ chartRingZ y c :=
      pow_mem (prod_mem fun k _ => pow_mem (hgen k) _) _
    have hk : ∀ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * ((q * e k : ℕ) : ℤ))) =
        y ⟨k, c k⟩ ^ (-((τ : ℤ) * a k)) * ((y ⟨k, c k⟩ ^ b k) ^ τ)⁻¹ := fun k => by
      rw [← pow_mul, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (hc k)]
      congr 1
      push_cast
      linear_combination (τ : ℤ) * hb k
    have key : u * aeval y W ^ τ * ∏ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * ((q * e k : ℕ) : ℤ))) =
        (u * ∏ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * a k))) * (∏ k, (y ⟨k, i k⟩ / y ⟨k, c k⟩) ^ b k) ^ τ := by
      rw [hWy, Finset.prod_congr rfl fun k _ => hk k, Finset.prod_mul_distrib]
      simp only [div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib,
        inv_pow]
      ring
    rw [key]
    exact mul_mem (hu c hc) (Subalgebra.algebraMap_mem (integralClosure (chartRingZ y c) Ω)
      (⟨_, hr⟩ : chartRingZ y c))
  obtain ⟨F, hF0, hFh, hFb⟩ := hF τ _ hs (mul_ne_zero hu0 (pow_ne_zero _ hWy0))
  refine ⟨F, hF0, fun j => ?_, fun ζ hζ S hS M hM hrep => ?_⟩
  · calc F.degreeOf j ≤ F.totalDegree := degreeOf_le_totalDegree F j
      _ ≤ n * q * τ := hFh.totalDegree_le
      _ ≤ n * q * (τ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ τ)
  have hζ0 : ζ ≠ 0 := fun h0 => by
    have h1 := hζ 0
    rw [h0, Pi.zero_apply, norm_zero] at h1
    exact zero_ne_one h1
  have hζ1 : ‖ζ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (hζ j).le
  have hMC : 0 ≤ M * C ^ τ := mul_nonneg hM (pow_nonneg hC0 _)
  have key := hFb ζ hζ0 S hS (M * C ^ τ) hMC (fun z hzS hz => by
    obtain ⟨dg, dh, g, h, hg, hh, hd, hgh, hz0, hle⟩ := hrep z hzS
    refine ⟨dg + τ • b, dh, g * W ^ τ, h, isMultiHomog_mul hg (isMultiHomog_pow (isMultiHomog_secOf i b) τ), hh,
      fun k => ?_, ?_, hz0, ?_⟩
    · show dg k + τ • b k = dh k + τ * (q * e k)
      rw [smul_eq_mul]
      have h1 : ((dg k + τ * b k : ℕ) : ℤ) = ((dh k + τ * (q * e k) : ℕ) : ℤ) := by
        push_cast
        linear_combination hd k + (τ : ℤ) * hb k
      exact_mod_cast h1
    · rw [map_mul, map_pow, hgh]
      ring
    · have hcz := hCz z hz
      have hh0 : 0 ≤ (HermLine.ofMetrics (fun k => maxMetric ℂ (ι k)) a).h z :=
        ((HermLine.ofMetrics (fun k => maxMetric ℂ (ι k)) a).pos z hz.1).le
      simp only [map_mul, map_pow, norm_mul, norm_pow]
      calc ‖eval z (map (Int.castRingHom ℂ) g)‖ * ‖eval z (map (Int.castRingHom ℂ) W)‖ ^ τ
          ≤ (M * (HermLine.ofMetrics (fun k => maxMetric ℂ (ι k)) a).h z ^ τ *
              ‖eval z (map (Int.castRingHom ℂ) h)‖) * ‖eval z (map (Int.castRingHom ℂ) W)‖ ^ τ :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg _) _)
        _ = M * ((HermLine.ofMetrics (fun k => maxMetric ℂ (ι k)) a).h z *
              ‖eval z (map (Int.castRingHom ℂ) W)‖) ^ τ * ‖eval z (map (Int.castRingHom ℂ) h)‖ := by ring
        _ ≤ M * (C * ‖fun j => eval z (map (Int.castRingHom ℂ) (L j))‖ ^ q) ^ τ *
              ‖eval z (map (Int.castRingHom ℂ) h)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (mul_nonneg hh0 (norm_nonneg _)) hcz τ) hM) (norm_nonneg _)
        _ = M * C ^ τ * ‖fun j => eval z (map (Int.castRingHom ℂ) (L j))‖ ^ (q * τ) *
              ‖eval z (map (Int.castRingHom ℂ) h)‖ := by
            rw [mul_pow, ← pow_mul]
            ring)
  have hτn : τ * n ≤ n * (τ + 1) := by
    rw [Nat.mul_comm n]
    exact Nat.mul_le_mul_right n (Nat.le_succ τ)
  calc ‖eval ζ (map (Int.castRingHom ℂ) F)‖ ≤ M₀ ^ τ * ‖ζ‖ ^ (n * q * τ) * (M * C ^ τ) ^ n := key
    _ ≤ M₀ ^ τ * 1 * (M * C ^ τ) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hζ1)
          (pow_nonneg hM₀0 _)) (pow_nonneg hMC _)
    _ = M₀ ^ τ * C ^ (τ * n) * M ^ n := by
        rw [mul_pow, ← pow_mul]
        ring
    _ ≤ M₀ ^ (τ + 1) * C ^ (n * (τ + 1)) * M ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hM₀ (Nat.le_succ τ))
          (pow_le_pow_right₀ hC hτn) (pow_nonneg hC0 _) (pow_nonneg hM₀0 _)) (pow_nonneg hM _)
    _ = (M₀ * C ^ n) ^ (τ + 1) * M ^ n := by
        rw [mul_pow, ← pow_mul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
