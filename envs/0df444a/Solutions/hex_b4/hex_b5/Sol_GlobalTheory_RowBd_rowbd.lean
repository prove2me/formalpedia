-- Prove2me | solution 1 for GlobalTheory.RowBd.rowbd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:47:57.0474+00:00
-- url     : https://prove2.me/submissions/26b406cc-8600-438f-a524-afdf58a13757

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FirstDiffStatement
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinLatticeRowDifferenceSummableBound
import Theorems.hex_76.hex_93.Thm_GlobalTheory_RowBd_low
import Theorems.hex_4d.hex_18.Thm_GlobalTheory_RowBd_trm_le
import Theorems.hex_21.hex_83.Thm_GlobalTheory_RowBd_dif_le
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_RowBd_one_le_norm
import Theorems.hex_3c.hex_8d.Thm_GlobalTheory_RowBd_g_summ
import Theorems.hex_4c.hex_fa.Thm_GlobalTheory_RowBd_g_nonneg
import Theorems.hex_9f.hex_eb.Thm_GlobalTheory_RowBd_g_zero
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_RowBd_g_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1b.hex_b7.Thm_GlobalTheory_T_norm_trm_sub_trm_add_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.RowBd
namespace GlobalTheory.RowBd
theorem _root_.solution : ∀ j L : ℕ, 2 ≤ j → 0 < L → ∃ (C : ℝ) (A : ℕ), ∀ τ : ℍ, ∃ u : ℤ × ℤ → ℝ,
    Summable u ∧ ∑' x, u x ≤ C * (τ.im ^ A + (τ.im ^ A)⁻¹) ∧
    ∀ (s : ℝ) (x : ℤ × ℤ), 0 ≤ s → s ≤ 1 →
      ‖dif L (0, 1) (fun y : ℤ × ℤ => trm j s ((y.1 : ℂ) * τ + y.2)) x‖ ≤ u x := by
  intro j L hj hL
  obtain ⟨C1, hC1⟩ := GlobalTheory.T.norm_trm_sub_trm_add_le j
  set C1' := max C1 0 with hC1'
  have hC1'0 : 0 ≤ C1' := le_max_right _ _
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  set K : ℝ := 2 ^ (j + 3) * (4 * L) ^ 3 + 8 * C1' * L with hK
  have hK0 : 0 ≤ K := by positivity
  set S : ℝ := ∑' x : ℤ × ℤ, g x
  have hS : 0 ≤ S := tsum_nonneg g_nonneg
  refine ⟨K * S, j + 5, fun τ => ?_⟩
  set m := min 1 τ.im with hmdef
  have hm0 : 0 < m := lt_min one_pos τ.im_pos
  have hm1 : m ≤ 1 := min_le_left _ _
  set e := shear ⌊τ.re⌋ with he
  set M : ℝ := (m ^ (j + 5))⁻¹ with hM
  refine ⟨fun x => K * M * g (e x), ?_, ?_, ?_⟩
  · exact (e.summable_iff.mpr g_summ).mul_left _
  · rw [tsum_mul_left, e.tsum_eq g]
    have hMb : M ≤ τ.im ^ (j + 5) + (τ.im ^ (j + 5))⁻¹ := by
      rcases le_total 1 τ.im with h | h
      · have h' : m = 1 := min_eq_left h
        have := one_le_pow₀ h (n := j + 5)
        have : 0 ≤ (τ.im ^ (j + 5))⁻¹ := by positivity
        rw [hM, h', one_pow, inv_one]; linarith
      · have h' : m = τ.im := min_eq_right h
        have := pow_pos τ.im_pos (j + 5)
        rw [hM, h']; linarith
    calc K * M * S = K * S * M := by ring
      _ ≤ K * S * (τ.im ^ (j + 5) + (τ.im ^ (j + 5))⁻¹) :=
        mul_le_mul_of_nonneg_left hMb (mul_nonneg hK0 hS)
  · intro s x hs0 hs1
    set F : ℤ × ℤ → ℂ := fun y : ℤ × ℤ => trm j s ((y.1 : ℂ) * τ + y.2) with hF
    have hlow : ∀ y : ℤ × ℤ, m * ‖e y‖ ≤ 2 * ‖(y.1 : ℂ) * τ + y.2‖ := fun y => low τ y.1 y.2
    have hez : ∀ y : ℤ × ℤ, e y = 0 → y = 0 := fun y hy => by
      simp only [he, shear, Equiv.coe_fn_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hy ⊢
      obtain ⟨h1, h2⟩ := hy
      rw [h1, mul_zero, add_zero] at h2
      exact ⟨h1, h2⟩

    have hFb : ∀ y, ‖F y‖ ≤ ((m / 2) ^ (j + 2))⁻¹ := by
      intro y
      refine trm_le (by omega) hs0 hs1 (by positivity) (by linarith) ?_
      by_cases hy : y = 0
      · left; simp [hy]
      · right
        have h1 : 1 ≤ ‖e y‖ := one_le_norm (fun h => hy (hez y h))
        have := hlow y
        nlinarith
    have htr : ∀ r : ℕ, F (x + (r:ℤ) • ((0:ℤ), (1:ℤ))) =
        trm j s (((x.1 : ℂ) * τ + x.2) + (r:ℂ)) := by
      intro r; simp only [hF]; congr 1; simp; push_cast; ring
    have hM' : M = (m ^ (j + 2))⁻¹ * (m ^ 3)⁻¹ := by
      rw [hM, ← mul_inv, ← pow_add]
    have hm3 : 1 ≤ (m ^ 3)⁻¹ := (one_le_inv₀ (pow_pos hm0 _)).mpr (pow_le_one₀ hm0.le hm1)
    have ha0 : 0 < (m ^ (j + 2))⁻¹ := by positivity
    have hB0 : ((m / 2) ^ (j + 2))⁻¹ = 2 ^ (j + 2) * (m ^ (j + 2))⁻¹ := by
      rw [div_pow, inv_div, div_eq_mul_inv]
    set t := ‖(x.1 : ℂ) * τ + x.2‖ with ht
    set P := ‖e x‖ with hP
    have hxl : m * P ≤ 2 * t := hlow x
    have hP0 : 0 ≤ P := norm_nonneg _
    rcases le_or_gt (2 * (L:ℝ)) t with hA | hB
    ·
      have ht1 : 1 ≤ t := by linarith
      have ht0 : 0 < t := by linarith
      have hx0 : e x ≠ 0 := by
        intro h0
        have hx : x = 0 := hez x h0
        simp [ht, hx] at hA
        linarith
      have hP1 : 1 ≤ P := one_le_norm hx0
      have hstep : ∀ r ∈ Finset.range L, ‖F x - F (x + (r:ℤ) • ((0:ℤ), (1:ℤ)))‖ ≤
          C1' * L * (t ^ 3)⁻¹ := by
        intro r hr
        have hrL : (r:ℝ) ≤ L := by exact_mod_cast (Finset.mem_range.mp hr).le
        have hx' : F x = trm j s ((x.1 : ℂ) * τ + x.2) := rfl
        rw [htr, hx']
        have hra : ‖(r:ℂ)‖ = r := by simp
        have h := hC1 s ((x.1 : ℂ) * τ + x.2) (r:ℂ) hs0 hs1 ht1 (by rw [hra]; linarith)
        rw [hra, ← ht] at h
        have hpow : t ^ 3 ≤ t ^ (j + 1) := pow_le_pow_right₀ ht1 (by omega)
        have hr0 : (0:ℝ) ≤ r := by positivity
        calc _ ≤ C1 * r / t ^ (j + 1) := h
          _ ≤ C1' * r / t ^ (j + 1) := by gcongr; exact le_max_left _ _
          _ ≤ C1' * L / t ^ (j + 1) := by gcongr
          _ ≤ C1' * L / t ^ 3 := by gcongr
          _ = C1' * L * (t ^ 3)⁻¹ := by rw [div_eq_mul_inv]
      refine (dif_le hL _ F x _ hstep).trans ?_
      show C1' * L * (t ^ 3)⁻¹ ≤ K * M * g (e x)
      rw [g_ne hx0, hM']
      have hmP : 0 < m * P := by positivity
      have h8 : (t ^ 3)⁻¹ ≤ 8 * ((m * P) ^ 3)⁻¹ := by
        have h1 : (m * P) ^ 3 ≤ (2 * t) ^ 3 := pow_le_pow_left₀ hmP.le hxl 3
        have h2 : ((2 * t) ^ 3)⁻¹ ≤ ((m * P) ^ 3)⁻¹ := inv_anti₀ (by positivity) h1
        rw [mul_pow, mul_inv] at h2
        norm_num at h2
        linarith
      have hmp : ((m * P) ^ 3)⁻¹ = (m ^ 3)⁻¹ * (P ^ 3)⁻¹ := by rw [mul_pow, mul_inv]
      have hq0 : 0 ≤ (m ^ 3)⁻¹ * (P ^ 3)⁻¹ := by positivity
      have hK1 : 8 * C1' * L ≤ K := by
        have : (0:ℝ) ≤ 2 ^ (j + 3) * (4 * L) ^ 3 := by positivity
        rw [hK]; linarith
      calc C1' * L * (t ^ 3)⁻¹ ≤ C1' * L * (8 * ((m ^ 3)⁻¹ * (P ^ 3)⁻¹)) := by
            rw [← hmp]; exact mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = (8 * C1' * L) * 1 * ((m ^ 3)⁻¹ * (P ^ 3)⁻¹) := by ring
        _ ≤ K * (m ^ (j + 2))⁻¹ * ((m ^ 3)⁻¹ * (P ^ 3)⁻¹) := by
            gcongr
            exact (one_le_inv₀ (pow_pos hm0 _)).mpr (pow_le_one₀ hm0.le hm1)
        _ = K * ((m ^ (j + 2))⁻¹ * (m ^ 3)⁻¹) * (P ^ 3)⁻¹ := by ring
    ·
      have hstep : ∀ r ∈ Finset.range L, ‖F x - F (x + (r:ℤ) • ((0:ℤ), (1:ℤ)))‖ ≤
          2 * ((m / 2) ^ (j + 2))⁻¹ := by
        intro r _
        have h1 := hFb x
        have h2 := hFb (x + (r:ℤ) • ((0:ℤ), (1:ℤ)))
        exact (norm_sub_le _ _).trans (by linarith)
      refine (dif_le hL _ F x _ hstep).trans ?_
      show 2 * ((m / 2) ^ (j + 2))⁻¹ ≤ K * M * g (e x)
      rw [hB0, hM']
      have hK2 : 2 ^ (j + 3) * (4 * L) ^ 3 ≤ K := by
        have : 0 ≤ 8 * C1' * L := by positivity
        rw [hK]; linarith
      have h2j : (2:ℝ) * 2 ^ (j + 2) = 2 ^ (j + 3) := by ring
      by_cases hx0 : e x = 0
      · rw [hx0, g_zero]
        have h4 : (1:ℝ) ≤ (4 * L) ^ 3 := one_le_pow₀ (by linarith)
        have hK3 : 2 ^ (j + 3) ≤ K := by
          have : (2:ℝ) ^ (j + 3) * 1 ≤ 2 ^ (j + 3) * (4 * L) ^ 3 := by gcongr
          linarith
        calc 2 * (2 ^ (j + 2) * (m ^ (j + 2))⁻¹) = 2 ^ (j + 3) * (m ^ (j + 2))⁻¹ * 1 := by
              rw [← h2j]; ring
          _ ≤ K * (m ^ (j + 2))⁻¹ * (m ^ 3)⁻¹ := by gcongr
          _ = _ := by ring
      · rw [g_ne hx0]
        have hP1 : 1 ≤ P := one_le_norm hx0
        have hmP : 0 < m * P := by positivity
        have hmPL : (m * P) ^ 3 ≤ (4 * L) ^ 3 := pow_le_pow_left₀ hmP.le (by linarith) 3
        have hinv : ((4 * (L:ℝ)) ^ 3)⁻¹ ≤ (m ^ 3)⁻¹ * (P ^ 3)⁻¹ := by
          rw [← mul_inv, ← mul_pow]; exact inv_anti₀ (by positivity) hmPL
        have h4 : (0:ℝ) < (4 * L) ^ 3 := by positivity
        calc 2 * (2 ^ (j + 2) * (m ^ (j + 2))⁻¹)
            = 2 ^ (j + 3) * (4 * L) ^ 3 * (m ^ (j + 2))⁻¹ * ((4 * (L:ℝ)) ^ 3)⁻¹ := by
              rw [← h2j]; field_simp
          _ ≤ K * (m ^ (j + 2))⁻¹ * ((m ^ 3)⁻¹ * (P ^ 3)⁻¹) := by gcongr
          _ = K * ((m ^ (j + 2))⁻¹ * (m ^ 3)⁻¹) * (P ^ 3)⁻¹ := by ring
end GlobalTheory.RowBd
