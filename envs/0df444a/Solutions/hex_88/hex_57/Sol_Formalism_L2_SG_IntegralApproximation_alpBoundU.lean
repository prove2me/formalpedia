-- Prove2me | solution 1 for Formalism.L2.SG.IntegralApproximation.alpBoundU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:17.9433+00:00
-- url     : https://prove2.me/submissions/82567e0b-220a-4bde-89e1-41a5a39abdd6

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_e6.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralApproximation
import Theorems.hex_31.hex_7c.Thm_Formalism_L2_SG_IntegralApproximation_card_res_le
import Theorems.hex_84.hex_7d.Thm_Formalism_L2_SG_IntegralApproximation_one_lt_card_res
import Theorems.hex_9e.hex_08.Thm_Formalism_L2_SG_IntegralApproximation_absNorm_two_le
import Theorems.hex_15.hex_7d.Thm_Formalism_L2_SG_IntegralApproximation_aPD_bounds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.IntegralApproximation
open Formalism.L2.SG.DataInst Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.IntegralApproximation
theorem _root_.solution (D : Formalism.BasicNotions.D7) :
    2 * D.R.rS + 2 + D.R.f + 5 ≤ D.R.k → ∀ (u u' : D.what₂.Word) (p : PlF D),
      Real.exp (-(2 * (((Nat.card (IsLocalRing.ResidueField 𝒪[(D.s.atP p).Fp]) : ℝ)) ^
          (D.R.k - 2 * D.R.rS - 2))⁻¹)) ≤ alpD u u' p ∧
        alpD u u' p ≤ Real.exp (2 * (((Nat.card (IsLocalRing.ResidueField 𝒪[(D.s.atP p).Fp]) : ℝ)) ^
          (D.R.k - 2 * D.R.rS - 2))⁻¹) := by
  intro hk u u' p
  set m := D.R.k - 2 * D.R.rS - 2 with hm
  set q : ℝ := (Nat.card (IsLocalRing.ResidueField 𝒪[(D.s.atP p).Fp]) : ℝ) with hq
  have hN2 : 2 ≤ Ideal.absNorm p.asIdeal := absNorm_two_le p
  have hq1 : (1 : ℝ) < q := by rw [hq]; exact_mod_cast one_lt_card_res (D.s.atP p)
  have hqN : q ≤ ((Ideal.absNorm p.asIdeal : ℕ) : ℝ) := by rw [hq]; exact_mod_cast card_res_le (D.s.atP p)
  set x : ℝ := ((Ideal.absNorm p.asIdeal : ℕ) : ℝ)⁻¹ with hx
  have hk1 : 1 ≤ D.R.k := by omega
  have hkm : D.R.k = m + (2 * D.R.rS + 2) := by omega
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hx, inv_le_comm₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ ((Ideal.absNorm p.asIdeal : ℕ) : ℝ) := by exact_mod_cast hN2
    linarith
  have hkey : 8 * x ^ D.R.k ≤ 2 * (q ^ m)⁻¹ := by
    have h1 : x ^ D.R.k = x ^ m * x ^ (2 * D.R.rS + 2) := by rw [← pow_add, ← hkm]
    have h2 : x ^ (2 * D.R.rS + 2) ≤ x ^ 2 := pow_le_pow_of_le_one hx0 (by linarith) (by omega)
    have h3 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have h4 : x ^ m ≤ (q ^ m)⁻¹ := by
      rw [hx, inv_pow]
      apply inv_anti₀ (pow_pos (by linarith) m)
      exact pow_le_pow_left₀ (by linarith) hqN m
    have h5 : 0 ≤ x ^ m := pow_nonneg hx0 m
    have h6 : x ^ m * x ^ (2 * D.R.rS + 2) ≤ x ^ m * (1 / 4) :=
      mul_le_mul_of_nonneg_left (h2.trans h3) h5
    rw [h1]
    linarith
  have hA := aPD_bounds p (D.mem u).A.T hk1
  have hA' := aPD_bounds p (D.mem u').A.T hk1
  have hlow : Real.exp (-(2 * (q ^ m)⁻¹)) ≤ Real.exp (-(8 * x ^ D.R.k)) := Real.exp_le_exp.2 (by linarith)
  have hup : Real.exp (8 * x ^ D.R.k) ≤ Real.exp (2 * (q ^ m)⁻¹) := Real.exp_le_exp.2 hkey
  have hxk : 0 ≤ x ^ D.R.k := pow_nonneg hx0 _
  unfold alpD
  split_ifs
  · constructor
    · calc Real.exp (-(2 * (q ^ m)⁻¹)) ≤ Real.exp (-(8 * x ^ D.R.k)) := hlow
        _ ≤ Real.exp (-(4 * x ^ D.R.k)) := Real.exp_le_exp.2 (by linarith)
        _ ≤ aPD p (D.mem u).A.T := hA.1
    · calc aPD p (D.mem u).A.T ≤ Real.exp (4 * x ^ D.R.k) := hA.2
        _ ≤ Real.exp (8 * x ^ D.R.k) := Real.exp_le_exp.2 (by linarith)
        _ ≤ Real.exp (2 * (q ^ m)⁻¹) := hup
  · constructor
    · calc Real.exp (-(2 * (q ^ m)⁻¹)) ≤ Real.exp (-(8 * x ^ D.R.k)) := hlow
        _ = Real.exp (-(4 * x ^ D.R.k)) * Real.exp (-(4 * x ^ D.R.k)) := by
            rw [← Real.exp_add]
            ring_nf
        _ ≤ aPD p (D.mem u).A.T * aPD p (D.mem u').A.T :=
            mul_le_mul hA.1 hA'.1 (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hA.1)
    · calc aPD p (D.mem u).A.T * aPD p (D.mem u').A.T ≤ Real.exp (4 * x ^ D.R.k) * Real.exp (4 * x ^ D.R.k) :=
            mul_le_mul hA.2 hA'.2 (le_trans (Real.exp_pos _).le hA'.1) (Real.exp_pos _).le
        _ = Real.exp (8 * x ^ D.R.k) := by
            rw [← Real.exp_add]
            ring_nf
        _ ≤ Real.exp (2 * (q ^ m)⁻¹) := hup
end Formalism.L2.SG.IntegralApproximation
