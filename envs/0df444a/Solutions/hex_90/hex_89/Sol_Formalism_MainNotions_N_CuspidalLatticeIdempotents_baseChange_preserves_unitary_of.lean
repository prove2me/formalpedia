-- Prove2me | solution 1 for Formalism.MainNotions.N.CuspidalLatticeIdempotents.baseChange_preserves_unitary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:43.122013+00:00
-- url     : https://prove2.me/submissions/9e1015d7-8e87-4454-a469-31f5fc67d880

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_01.hex_3f.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropositionOneCentralCount
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_19.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesOverLiterature_RayPrimeCountAllToSquarefree
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Theorems.hex_2b.hex_fa.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_cond_ge_four
import Theorems.hex_f1.hex_d2.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_two_of_count
import Theorems.hex_3f.hex_84.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_dyadic_select
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CuspidalLatticeIdempotents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open scoped ComplexOrder
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace Formalism.MainNotions.N.CuspidalLatticeIdempotents
theorem _root_.solution (D : D7) (c₀ c₂ c₁ : ℝ) (h0 : 0 < c₀) (h1 : 2 ^ 14 / c₀ ≤ c₁) (h2 : c₂ ≤ c₁)
    (hM : ArithmeticCylinders.MrayRay D 1) (hP : ArithmeticCylinders.adm2 D c₀ c₂) : ArithmeticCylinders.Conclusion1 D c₁ := by
  classical
  intro X hX hc1 hd1 hr21 hH1 hH2
  have hc4 : (4 : ℝ) ≤ (D.ntypes.cond : ℝ) := cond_ge_four D
  have hc4N : 4 ≤ D.ntypes.cond := by exact_mod_cast hc4
  set c : ℝ := (D.ntypes.cond : ℝ) with hcdef
  have hc0 : 0 < c := by linarith
  have hcne : c ≠ 0 := hc0.ne'
  have hc1' : 1 ≤ c := by linarith
  have hN21 : (21 : ℝ) ≤ (D.R.r : ℝ) := by exact_mod_cast hr21
  set N : ℝ := (D.R.r : ℝ) with hNdef
  set t : ℝ := X * c ^ (-(20 : ℝ)) with htdef
  have hc20 : c ^ (-(20 : ℝ)) = (c ^ 20)⁻¹ := by rw [Real.rpow_neg hc0.le]; norm_cast
  have ht0 : 0 < t := by rw [htdef, hc20]; positivity
  have hXt : X = t * c ^ 20 := by rw [htdef, hc20]; field_simp
  set B : ℝ := N ^ 4 * c ^ 500 with hBdef
  have hN1 : 1 ≤ N := by linarith
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) (one_le_pow₀ hc1')
  have htq : (t ^ (1 / 4 : ℝ)) ^ 4 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have htB : B ^ 4 ≤ t := by
    have := pow_le_pow_left₀ (by positivity) hH1 4
    rwa [htq] at this
  have ht1 : 1 ≤ t := le_trans (one_le_pow₀ hB1) htB
  have hX1737 : c ^ 1737 ≤ X := by
    have hcB : c ^ 2000 ≤ B ^ 4 := by
      have : c ^ 500 ≤ B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN1)
      calc c ^ 2000 = (c ^ 500) ^ 4 := by ring
        _ ≤ B ^ 4 := pow_le_pow_left₀ (by positivity) this 4
    calc c ^ 1737 ≤ c ^ 2020 := pow_le_pow_right₀ hc1' (by norm_num)
      _ = c ^ 2000 * c ^ 20 := by ring
      _ ≤ t * c ^ 20 := mul_le_mul_of_nonneg_right (hcB.trans htB) (by positivity)
      _ = X := hXt.symm
  have hX1 : 1 < X := lt_of_lt_of_le (one_lt_pow₀ (by linarith) (by norm_num)) hX1737
  have hlog : 0 < Real.log X := Real.log_pos hX1

  have hA := hP hM (le_trans h2 hd1) X hX1737
  have hA8 : 8 * t ≤ (ArithmeticCylinders.admissiblePrimesLE D X : ℝ) := by
    refine le_trans ?_ hA
    have hc₀c : 2 ^ 14 ≤ c₀ * c := by
      have := h1.trans hc1
      rw [div_le_iff₀ h0] at this
      linarith
    have step1 : c₀ / 2 * ((4 * c ^ 3) ^ 5)⁻¹ * X / (c ^ 3 * c) ≤
        c₀ / 2 * ((4 * c ^ 3) ^ 5)⁻¹ * X / (c ^ 3 * Real.log X) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hH2 (by positivity)
    refine le_trans ?_ step1
    have e : c₀ / 2 * ((4 * c ^ 3) ^ 5)⁻¹ * X / (c ^ 3 * c) = c₀ * c * t / 2 ^ 11 := by
      rw [hXt]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hc₀c ht0.le]

  set M : ℕ := D.ntypes.cond ^ 20 with hMdef
  have hM2 : 2 ≤ M := by
    calc 2 ≤ 4 ^ 20 := by norm_num
      _ ≤ D.ntypes.cond ^ 20 := Nat.pow_le_pow_left hc4N 20
  set J : ℕ := Nat.log 2 M with hJdef
  have hJ1 : 1 ≤ J := Nat.log_pos (by norm_num) hM2
  have hJle : 2 ^ J ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hJlt : M < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hMc : (M : ℝ) = c ^ 20 := by rw [hMdef]; push_cast; rfl
  have hJleR : (2 : ℝ) ^ J ≤ c ^ 20 := by rw [← hMc]; exact_mod_cast hJle
  have hJltR : c ^ 20 < (2 : ℝ) ^ (J + 1) := by rw [← hMc]; exact_mod_cast hJlt
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  have hlowt : t ≤ X / 2 ^ J := by
    rw [hXt, le_div_iff₀ h2J]
    exact mul_le_mul_of_nonneg_left hJleR ht0.le
  have hlow2t : X / 2 ^ J < 2 * t := by
    rw [hXt, div_lt_iff₀ h2J]
    have : c ^ 20 < 2 * 2 ^ J := by
      have h' := hJltR
      rw [pow_succ (2 : ℝ) J] at h'
      linarith
    nlinarith
  obtain ⟨j, hj, hcnt⟩ := dyadic_select D X (c ^ (-(20 : ℝ))) J hX (Real.rpow_pos_of_pos hc0 _) hlow2t hA8
  have hjJ : j + 1 ≤ J := Finset.mem_range.mp hj
  set Y : ℝ := X / 2 ^ (j + 1) with hYdef
  have hYt : t ≤ Y := by
    refine le_trans hlowt ?_
    rw [hYdef]
    exact div_le_div_of_nonneg_left hX.le (by positivity) (pow_le_pow_right₀ (by norm_num) hjJ)
  have hYX : Y ≤ X / 2 := by
    rw [hYdef]
    exact div_le_div_of_nonneg_left hX.le (by norm_num) (by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
  have hY0 : 0 < Y := lt_of_lt_of_le ht0 hYt
  have hY1 : 1 ≤ Y := le_trans ht1 hYt

  have hYq : B ≤ Y ^ (1 / 4 : ℝ) := le_trans hH1 (Real.rpow_le_rpow ht0.le hYt (by norm_num))
  have hB20 : 20 * N ^ 3 * c ^ 20 < B := by
    have hc500 : c ^ 20 ≤ c ^ 500 := pow_le_pow_right₀ hc1' (by norm_num)
    have hN3 : 0 < N ^ 3 * c ^ 20 := by positivity
    calc 20 * N ^ 3 * c ^ 20 < 21 * (N ^ 3 * c ^ 20) := by nlinarith
      _ ≤ N * (N ^ 3 * c ^ 20) := mul_le_mul_of_nonneg_right hN21 hN3.le
      _ = N ^ 4 * c ^ 20 := by ring
      _ ≤ N ^ 4 * c ^ 500 := mul_le_mul_of_nonneg_left hc500 (by positivity)
  have hsplit : Y = Y ^ ((3 : ℝ) / 4) * Y ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hY0]; norm_num
  have hcount : 20 * N ^ 3 * Y ^ ((3 : ℝ) / 4) < (ArithmeticCylinders.admissiblePrimesDyadic D Y : ℝ) := by
    refine lt_of_lt_of_le ?_ hcnt
    have hy0 : 0 < Y ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hY0 _
    rw [hc20]
    have key : 20 * N ^ 3 * c ^ 20 < Y ^ (1 / 4 : ℝ) := lt_of_lt_of_le hB20 hYq
    have : 20 * N ^ 3 * Y ^ ((3 : ℝ) / 4) * c ^ 20 < Y :=
      calc 20 * N ^ 3 * Y ^ ((3 : ℝ) / 4) * c ^ 20 = Y ^ ((3 : ℝ) / 4) * (20 * N ^ 3 * c ^ 20) := by ring
        _ < Y ^ ((3 : ℝ) / 4) * Y ^ (1 / 4 : ℝ) := mul_lt_mul_of_pos_left key hy0
        _ = Y := hsplit.symm
    rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    exact this
  obtain ⟨g₁, g₂, hg⟩ := two_of_count D Y hY1 hcount
  exact ⟨Y, hYt, hYX, ⟨g₁, g₂, hg⟩, hcnt⟩
end Formalism.MainNotions.N.CuspidalLatticeIdempotents
