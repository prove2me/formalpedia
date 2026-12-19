-- Prove2me | solution 2 for Formalism.CohomologicalDescent.E.thick_exceptional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:11:56.483583+00:00
-- url     : https://prove2.me/submissions/bc18b642-ed2b-4ee4-b67a-37269c4aaa52

import Definitions.hex_77.hex_87.Def_Formalism_PieriBlockIdeals_StatementE
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_14.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional
import Theorems.hex_11.hex_fc.Thm_Formalism_CohomologicalDescent_E_res_anti_shift
import Theorems.hex_a2.hex_6e.Thm_Formalism_CohomologicalDescent_E_one_le_k_of_hyp
import Theorems.hex_7e.hex_29.Thm_Formalism_CohomologicalDescent_E_kc_cast_le_k
import Theorems.hex_2f.hex_bb.Thm_Formalism_CohomologicalDescent_Down_hL
import Theorems.hex_ec.hex_40.Thm_Formalism_CohomologicalDescent_SL2BinomialLattices_log_le_log_bound
import Theorems.hex_94.hex_b4.Thm_Formalism_CohomologicalDescent_SL2BinomialLattices_size_large
import Theorems.hex_fe.hex_22.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_exponent_mul_log_le_choose_mul_log
import Theorems.hex_85.hex_d5.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_floor_height_le_height
import Theorems.hex_8b.hex_d6.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_kc_cast_le_k
import Theorems.hex_da.hex_43.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_one_le_floor_height
import Theorems.hex_58.hex_09.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_one_le_h
import Theorems.hex_28.hex_8a.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_one_le_k_of_hyp
import Theorems.hex_08.hex_29.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_rest_near_holds
import Theorems.hex_c8.hex_c3.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_restriction_lambda_antitone
import Theorems.hex_13.hex_2e.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_restriction_lambda_antitone_kc
import Theorems.hex_33.hex_68.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_shape_a_real_holds
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open TensorProduct MvPolynomial
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.E
open Formalism.UG Formalism.RankGapBounds.FormsTensorLocalization Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.LD Formalism.CohomologicalDescent.UnitNormBounds Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
namespace Formalism.CohomologicalDescent.E
theorem _root_.solution : ThickAE := by
  intro hI hC P hH hL ι W hW J τ hτ l hl
  obtain ⟨sh, hS0, hE0⟩ := shape_a_real_holds P hH hL ι W hW τ hτ
  have hh := one_le_h P hH
  have hh0 := floor_height_le_height P hH
  have h := hI P.Nr (W.lam τ) (restriction_lambda_antitone hW τ) l hl 0 (h0 P)
    (fun a ha => by
      have h1 := sh.inRange ⟨a, ha⟩
      rw [zero_add]
      exact h1)
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    apply h.2
    have h1 : (h0 P : ℝ) < (l : ℝ) := lt_of_le_of_lt hh0 hlt
    exact_mod_cast h1
  · exact exponent_mul_log_le_choose_mul_log P.Nr l _ _ _ h.1 hh0 hh
  · intro hle
    have heta : (W.U P τ (kc P) - W.U P τ (P.Nr - 1)).toNat < l := by
      have ht1 : (1 : ℝ) ≤ (P.t : ℝ) := by
        have := hH.t_ge
        exact_mod_cast (show 1 ≤ P.t by omega)
      have h1 : (((W.U P τ (kc P) - W.U P τ (P.Nr - 1)).toNat : ℕ) : ℝ) < (l : ℝ) := by
        linarith
      exact_mod_cast h1
    have hjq := (rest_near_holds P hH ι W hW τ).2.2.2.1
    have hrows := hW.what₂ τ
    have hNk : P.Nr - kc P ≤ P.m + P.t := by omega
    have hs := SL2BinomialLattices.size_large l P.Nr (kc P) (h0 P) _ _ 0 P.m P.t _ _ _ hl sh (Nat.zero_le _) heta.le hNk
    have hkN : kc P ≤ P.Nr := sh.k_le
    have hcut := hC P.Nr (W.lam τ) (restriction_lambda_antitone hW τ) l hl 0 (h0 P)
      (fun a ha => by
        have h1 := sh.inRange ⟨a, ha⟩
        rw [zero_add]
        exact h1) (kc P) hkN
    have hcl := (hI (kc P) (W.lam τ) (restriction_lambda_antitone_kc hW τ) l hl
      (W.xm τ - ((P.Nr : ℤ) - (kc P : ℤ))) (W.xp τ - W.xm τ).toNat (fun a ha => by
        have h1 := hW.cloud τ a ha
        have h2 := (hW.window τ).2.1
        unfold Wts.U UN at h1
        unfold UN
        omega)).1
    have hrest := (hI (P.Nr - kc P) (fun i => W.lam τ (kc P + i)) (res_anti_shift (restriction_lambda_antitone hW τ)) l hl
      (W.U P τ (P.Nr - 1)) (W.U P τ (kc P) - W.U P τ (P.Nr - 1)).toNat (fun a ha => by
        have h1 := sh.restIn ⟨kc P + a, by omega⟩ (by simp)
        simp only at h1
        unfold Wts.U UN at h1 ⊢
        push_cast at h1 ⊢
        omega)).2 heta
    have hexN : W.ex P τ l ≤ (kc P).choose 2 * Nat.log l (W.xp τ - W.xm τ).toNat +
        kc P * (P.Nr - kc P) * Nat.log l (h0 P) := by
      have e0 : W.ex P τ l = LA.exZ P.Nr P.Nr le_rfl (res P.Nr (W.lam τ)) l := rfl
      rw [e0]
      rw [hrest, add_zero] at hcut
      exact hcut.trans (Nat.add_le_add_right hcl _)
    have hexR : (W.ex P τ l : ℝ) ≤ ((kc P).choose 2 : ℝ) * (Nat.log l (W.xp τ - W.xm τ).toNat : ℝ) +
        (kc P : ℝ) * ((P.Nr - kc P : ℕ) : ℝ) * (Nat.log l (h0 P) : ℝ) := by
      exact_mod_cast hexN
    have hlg0 : (0 : ℝ) ≤ Real.log (l : ℝ) := Real.log_natCast_nonneg l
    have g1 := SL2BinomialLattices.log_le_log_bound l (W.xp τ - W.xm τ).toNat
    have g2 := SL2BinomialLattices.log_le_log_bound l (h0 P)
    have hmain : (W.ex P τ l : ℝ) * Real.log l ≤
        (kc P : ℝ) * ((P.Nr - kc P : ℕ) : ℝ) * Real.log (h0 P : ℕ) +
          ((kc P).choose 2 : ℝ) * Real.log ((W.xp τ - W.xm τ).toNat : ℕ) := by
      calc (W.ex P τ l : ℝ) * Real.log l
          ≤ (((kc P).choose 2 : ℝ) * (Nat.log l (W.xp τ - W.xm τ).toNat : ℝ) +
              (kc P : ℝ) * ((P.Nr - kc P : ℕ) : ℝ) * (Nat.log l (h0 P) : ℝ)) * Real.log l :=
            mul_le_mul_of_nonneg_right hexR hlg0
        _ = ((kc P).choose 2 : ℝ) * ((Nat.log l (W.xp τ - W.xm τ).toNat : ℝ) * Real.log l) +
              (kc P : ℝ) * ((P.Nr - kc P : ℕ) : ℝ) * ((Nat.log l (h0 P) : ℝ) * Real.log l) := by ring
        _ ≤ ((kc P).choose 2 : ℝ) * Real.log ((W.xp τ - W.xm τ).toNat : ℕ) +
              (kc P : ℝ) * ((P.Nr - kc P : ℕ) : ℝ) * Real.log (h0 P : ℕ) :=
            add_le_add (mul_le_mul_of_nonneg_left g1 (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left g2 (by positivity))
        _ = _ := by ring
    refine (hmain.trans hs.2).trans ?_
    have hk := kc_cast_le_k P
    have hk0 : (0 : ℝ) ≤ (kc P : ℝ) := Nat.cast_nonneg _
    have h01 : (1 : ℝ) ≤ (h0 P : ℝ) := by exact_mod_cast one_le_floor_height P hH
    have hl1 : 0 ≤ Real.log (3 * (h0 P : ℝ)) := Real.log_nonneg (by linarith)
    have hl2 : Real.log (3 * (h0 P : ℝ)) ≤ Real.log (3 * P.h) :=
      Real.log_le_log (by linarith) (by linarith)
    have hmt : (0 : ℝ) ≤ (P.m : ℝ) + (P.t : ℝ) := by positivity
    have t1 : (kc P : ℝ) * ((P.m : ℝ) + (P.t : ℝ)) * Real.log (3 * (h0 P : ℝ)) ≤
        (P.k : ℝ) * ((P.m : ℝ) + (P.t : ℝ)) * Real.log (3 * P.h) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hk hmt) hl2 hl1
        (mul_nonneg (Nat.cast_nonneg _) hmt)
    have hk1 : (1 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast one_le_k_of_hyp P hH
    have hSk : 0 ≤ Real.log (P.S + (P.k : ℝ)) := Real.log_nonneg (by linarith [hH.S_nonneg])
    have t2 : (kc P : ℝ) ^ 2 * Real.log ((((W.xp τ - W.xm τ).toNat : ℕ) : ℝ) + (kc P : ℝ)) ≤
        (P.k : ℝ) ^ 2 * Real.log (P.S + (P.k : ℝ)) := by
      rcases Nat.eq_zero_or_pos (kc P) with h0 | h0
      · rw [h0]
        simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        positivity
      · have hc1 : (1 : ℝ) ≤ (kc P : ℝ) := by exact_mod_cast h0
        have hs0 : (0 : ℝ) ≤ (((W.xp τ - W.xm τ).toNat : ℕ) : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul (pow_le_pow_left₀ hk0 hk 2)
          (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith)) (by positivity)
    linarith
end Formalism.CohomologicalDescent.E
