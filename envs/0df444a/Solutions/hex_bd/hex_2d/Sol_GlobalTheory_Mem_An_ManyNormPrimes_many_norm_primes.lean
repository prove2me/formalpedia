-- Prove2me | solution 1 for GlobalTheory.Mem.An.ManyNormPrimes.many_norm_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:11:33.155564+00:00
-- url     : https://prove2.me/submissions/5eed04e4-9110-4ff1-8bc3-8d658b61ad4e

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_a7.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__QuadraticHeckeZeroEstimates_ea9382cec28607a3
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesShortIntervalLowerStatement
import Definitions.hex_8e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesDyadicLowerBound
import Theorems.hex_57.hex_13.Thm_GlobalTheory_Mem_An_ManyNormPrimes_ev_log_sq
import Theorems.hex_3b.hex_8e.Thm_GlobalTheory_Mem_An_ManyNormPrimes_ev_exp
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_Mem_An_ManyNormPrimes_core
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans
import Theorems.hex_50.hex_52.Thm_GlobalTheory_T_norm_primes_short_interval_lower
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.ManyNormPrimes
namespace GlobalTheory.Mem.An.ManyNormPrimes
theorem _root_.solution : GlobalTheory.Mem.An.QuadraticHeckeZeroEstimates → ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n q d : ℕ, 1 ≤ n → Rowq x eps n q d → ∀ Y : ℝ, 0 < Y → 8 * x ^ eps ≤ Real.log Y → Y ^ ((9 : ℝ) / 10) ≤ ((normPrimes d (4 * n * q * d) Y (2 * Y)).card : ℝ) := by
  intro hTZ eps he _
  obtain ⟨C₀, Cr, cr, c, hC₀, hCr, hcr, hc, H⟩ := GlobalTheory.T.norm_primes_short_interval_lower hTZ
  have hT : Tendsto (fun x : ℝ => x ^ (eps / 5)) atTop atTop := tendsto_rpow_atTop (by positivity)
  have E : ∀ᶠ t : ℝ in atTop, 10000 ≤ t ∧ C₀ ≤ t ∧ Cr * Real.exp (-cr * t) ≤ 1 / 200 ∧
      40 * Real.exp (-(1 / 20) * t) ≤ c := by
    filter_upwards [eventually_ge_atTop 10000, eventually_ge_atTop C₀,
      ev_exp Cr cr (1 / 200) hcr (by norm_num), ev_exp 40 (1 / 20) c (by norm_num) hc] with t a b c d
    exact ⟨a, b, c, d⟩
  have hlog : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    ((hT.eventually E).and ((ev_log_sq eps he).and (hlog.and (eventually_gt_atTop (0 : ℝ)))))
  refine ⟨x₀, fun x hx n q d hn hR Y hY hYx => ?_⟩
  obtain ⟨⟨t1, t2, t3, t4⟩, hl, hl1, hx0⟩ := hx₀ x hx
  obtain ⟨hq, -, -, -, hd, hd16, hdl, -, -, -, hN⟩ := hR
  have hxe : x ^ eps = (x ^ (eps / 5)) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  unfold GlobalTheoryTheory.X2 at hdl
  set t := x ^ (eps / 5) with ht
  have hd100 : 100 ≤ d := by
    have a1 : t ≤ t * Real.log x ^ 2 :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ hl1)
    have a2 := Real.add_one_le_exp (t * Real.log x ^ 2)
    have a3 : (100 : ℝ) ≤ √(Real.exp (t * Real.log x ^ 2)) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have : (100 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hM : 4 * d ≤ 4 * n * q * d := by
    have : 1 ≤ n * q := Nat.mul_pos hn hq1
    nlinarith
  set M : ℕ := 4 * n * q * d with hMdef
  have hMc : (M : ℝ) = 4 * n * q * d := by rw [hMdef]; push_cast; ring
  rw [← hMc] at hN
  have hMr : 4 * (d : ℝ) ≤ M := by exact_mod_cast hM
  have hdr : (100 : ℝ) ≤ d := by exact_mod_cast hd100
  have hB1 : (1 : ℝ) < 4 * (d : ℝ) * (M : ℝ) ^ 2 := by nlinarith
  have hBt : Real.log (4 * (d : ℝ) * (M : ℝ) ^ 2) ≤ 8 * t ^ 2 := by
    have b1 : 4 * (d : ℝ) * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith [sq_nonneg (M : ℝ)]
    have b2 := Real.log_le_log (by linarith) b1
    rw [Real.log_pow] at b2
    push_cast at b2
    nlinarith
  obtain ⟨k1, k2, k3, k4⟩ := core C₀ Cr cr c t _ Y hC₀ hCr hcr hc t1 t2 t3 t4 hB1 hBt hY
    (by rw [← hxe]; exact hYx)
  have := H d M hd (by omega) hd100 (by omega) Y 1 k1 le_rfl k2 k3
  rw [show Y * (1 + 1) = 2 * Y by ring] at this
  exact k4.trans this
end GlobalTheory.Mem.An.ManyNormPrimes
