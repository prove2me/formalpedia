-- Prove2me | solution 1 for GlobalTheory.Mem.An.GoodLarge.psi_le_of_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:20.024307+00:00
-- url     : https://prove2.me/submissions/c31f9ee6-b188-4db2-aa41-c07c39ee5c2d

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_e4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrder
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIndicatorLeZsumR
import Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0TruncatedExplicitFormulaStatement
import Definitions.hex_12.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiChiSqrtLogBound
import Theorems.hex_06.hex_71.Thm_GlobalTheory_Mem_An_GoodLarge_zsumR_inv_norm_one_le
import Theorems.hex_64.hex_13.Thm_GlobalTheory_Mem_An_GoodLarge_zsumR_inv_norm_le
import Theorems.hex_d9.hex_25.Thm_GlobalTheory_Mem_An_GoodLarge_norm_zsum_le
import Theorems.hex_c4.hex_44.Thm_GlobalTheory_Mem_An_GoodLarge_re_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_Mem_An_ZeroWindow_finite_and_one_le_zmult
import Theorems.hex_c3.hex_e7.Thm_GlobalTheory_Mem_An_zsumR_eq_sum_toFinset
import Theorems.hex_ed.hex_fd.Thm_GlobalTheory_Mem_An_zsumR_recip_le
import Theorems.hex_7f.hex_dd.Thm_GlobalTheory_T_norm_psi0_add_zsum_le_of_isPrimitive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.GoodLarge
namespace GlobalTheory.Mem.An.GoodLarge
theorem _root_.solution : GlobalTheory.Mem.An.ExplChi → GlobalTheory.Mem.An.LogDerOne → GlobalTheory.Mem.An.ZeroCount → Formalism.ZeroFreeDirichlet.ZFRDirichlet → GlobalTheory.Mem.An.ExplZeta → ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ ∀ (Q : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ Q → χ ≠ 1 → GlobalTheoryTheory.GoodFor Q χ → ∀ u : ℝ, Real.exp (Real.log Q ^ 2) ≤ u → ‖psiChi χ u‖ ≤ C₁ * u * Real.exp (-c₁ * Real.sqrt (Real.log u)) := by
  intro h1 h2 h3 h4 h5
  obtain ⟨A₀, hA₀⟩ := GlobalTheory.T.norm_psi0_add_zsum_le_of_isPrimitive h5 h1 h2
  obtain ⟨B₀, hB₀⟩ := zsumR_recip_le h3
  obtain ⟨c, hc, hc1, hre⟩ := re_le h4
  set A := max A₀ 0 with hA
  set B := max B₀ 0 with hB
  have hA0 : 0 ≤ A := le_max_right _ _
  have hB0 : 0 ≤ B := le_max_right _ _
  refine ⟨(1 + 1204 * B + A * (11 + 1200 * B)) * (24 / (c / 2) ^ 4), c / 2, by positivity, by positivity, ?_⟩
  intro Q q _ χ hQ hχ hg u hu
  have hQ0 : 0 < Q := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hlQ : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le hQ0]
    have := Real.exp_one_lt_d9
    linarith
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  have hlu : Real.log Q ^ 2 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu
  have hlu0 : 0 ≤ Real.log u := le_trans (sq_nonneg _) hlu
  set s := Real.sqrt (Real.log u) with hs
  have hss : s ^ 2 = Real.log u := Real.sq_sqrt hlu0
  have hQs : Real.log Q ≤ s := Real.le_sqrt_of_sq_le hlu
  have hs1 : 1 ≤ s := hlQ.trans hQs
  have hs0 : 0 < s := by linarith
  have hqs : Real.log q ≤ s := (Real.log_le_log (by linarith) hg.2.2.1).trans hQs
  have hq0 : 0 ≤ Real.log q := Real.log_nonneg hq
  have hT2 : 2 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hs2 : s ≤ s ^ 2 := by nlinarith
  have hs4 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs1 (by norm_num)
  have hTu : Real.exp s ≤ u := by
    rw [← Real.le_log_iff_exp_le hu0, ← hss]; exact hs2
  set M := u * Real.exp (-c * s) with hM
  have hM' : u / Real.exp s ≤ M := by
    rw [div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hu0.le
  have hM1 : 1 ≤ M := le_trans ((one_le_div (Real.exp_pos _)).2 hTu) hM'
  have hMz : ∀ ρ ∈ zerosIn χ 0 (Real.exp s), ‖(u : ℂ) ^ ρ‖ ≤ M := by
    intro ρ hρ
    have hre' := hre Q q χ hQ0 hχ hg s hs1 hqs ρ hρ
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Real.rpow_def_of_pos hu0]
    have e : M = Real.exp (Real.log u * (1 - c / s)) := by
      rw [hM]
      conv_lhs => rw [← Real.exp_log hu0]
      rw [← Real.exp_add, ← hss]
      congr 1
      field_simp
      ring
    rw [e]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hre' hlu0)
  obtain ⟨hb1, hb2⟩ := hB₀ q χ hg.1 (Real.exp s) hT2
  have hl1 : Real.log (q * Real.exp s) ^ 2 ≤ 4 * s ^ 4 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    nlinarith
  have hl2 : Real.log (3 * q) ≤ 3 * s ^ 4 := by
    rw [Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (x := 3) (by norm_num)
    linarith
  have hl2' : 0 ≤ Real.log (3 * q) := Real.log_nonneg (by linarith)
  have hc1' : zsumR χ 0 (Real.exp s) (fun ρ => if 1 < |ρ.im| then 1 / ‖ρ‖ else 0) ≤ B * (4 * s ^ 4) :=
    hb1.trans (mul_le_mul (le_max_left _ _) hl1 (sq_nonneg _) hB0)
  have hc2 : zsumR χ 0 1 (fun _ => 1) ≤ B * (3 * s ^ 4) :=
    hb2.trans (mul_le_mul (le_max_left _ _) hl2 hl2' hB0)
  have hS1 : zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) ≤ 1200 * B * s ^ 4 := by
    have := zsumR_inv_norm_one_le (by linarith) hg
    linarith
  have hS0 : 0 ≤ zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) := by
    rw [zsumR_eq_sum_toFinset χ 0 1 _ (ZeroWindow.finite_and_one_le_zmult q χ 0 1).1]
    exact Finset.sum_nonneg fun ρ _ => by positivity
  have hST : zsumR χ 0 (Real.exp s) (fun ρ => 1 / ‖ρ‖) ≤ 1204 * B * s ^ 4 := by
    have := zsumR_inv_norm_le (by linarith) hg (Real.exp s)
    linarith
  have hZ : ‖zsum χ 0 (Real.exp s) (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤ M * (1204 * B * s ^ 4) :=
    (norm_zsum_le χ u _ M hMz).trans (mul_le_mul_of_nonneg_left hST (by linarith))
  have hE := hA₀ q χ hg.1 u (Real.exp s) hT2 hTu
  have hp : GlobalTheoryTheory.psi0 χ u = psiChi χ u := by
    rw [GlobalTheoryTheory.psi0, if_neg hχ, sub_zero, psiChi]
  rw [hp] at hE
  have hl3 : Real.log (q * u * Real.exp s) ^ 2 ≤ 9 * s ^ 4 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, ← hss]
    calc _ ≤ (3 * s ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have hl4 : Real.log (q * u) ≤ 2 * s ^ 4 := by
    rw [Real.log_mul (by positivity) (by positivity), ← hss]
    linarith
  have hl4' : 0 ≤ Real.log (q * u) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have he1 : u * Real.log (q * u * Real.exp s) ^ 2 / Real.exp s ≤ M * (9 * s ^ 4) := by
    rw [mul_div_right_comm]
    exact mul_le_mul hM' hl3 (sq_nonneg _) (by linarith)
  have he2 : 2 * s ^ 4 + 1200 * B * s ^ 4 ≤ M * (2 * s ^ 4 + 1200 * B * s ^ 4) :=
    le_mul_of_one_le_left (by positivity) hM1
  have hE' : ‖psiChi χ u + zsum χ 0 (Real.exp s) (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
      A * (M * (9 * s ^ 4) + M * (2 * s ^ 4 + 1200 * B * s ^ 4)) :=
    hE.trans (mul_le_mul (le_max_left _ _) (by linarith)
      (add_nonneg (add_nonneg (by positivity) hl4') hS0) hA0)
  have hfin : ‖psiChi χ u‖ ≤ (1 + 1204 * B + A * (11 + 1200 * B)) * (M * s ^ 4) := by
    have h := norm_sub_le (psiChi χ u + zsum χ 0 (Real.exp s) (fun ρ => (u : ℂ) ^ ρ / ρ))
      (zsum χ 0 (Real.exp s) (fun ρ => (u : ℂ) ^ ρ / ρ))
    rw [add_sub_cancel_right] at h
    have : 0 ≤ M * s ^ 4 := by positivity
    linarith
  have hsq : s ^ 4 ≤ 24 / (c / 2) ^ 4 * Real.exp (c / 2 * s) := by
    have h := Real.pow_div_factorial_le_exp (c / 2 * s) (by positivity) 4
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [mul_pow] at h
    norm_num [Nat.factorial] at h
    linarith
  refine hfin.trans ?_
  have e : Real.exp (-(c / 2) * s) = Real.exp (-c * s) * Real.exp (c / 2 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ (1 + 1204 * B + A * (11 + 1200 * B)) * (M * (24 / (c / 2) ^ 4 * Real.exp (c / 2 * s))) := by
        gcongr
    _ = _ := by rw [e, hM]; ring
end GlobalTheory.Mem.An.GoodLarge
