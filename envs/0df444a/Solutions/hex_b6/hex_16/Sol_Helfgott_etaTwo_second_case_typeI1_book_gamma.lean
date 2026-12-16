-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_typeI1_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T02:03:12.76403+00:00
-- url     : https://prove2.me/submissions/d4fd1478-a5de-42de-9598-4814a0750db2

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_61.hex_74.Def_TG18b_SecondTypeI1
import Definitions.hex_27.hex_7a.Def_TG17_TotalMod
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Definitions.hex_a2.hex_a0.Def_TG15_Eta2LogFourier
import Definitions.hex_6f.hex_df.Def_TG14_TypeILogProof
import Definitions.hex_52.hex_e9.Def_TG13_SumTools
import Definitions.hex_c9.hex_5c.Def_TG12_TypeIProof
import Definitions.hex_6b.hex_3c.Def_TG11_BlockSums
import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_86.hex_bb.Def_TG9_TrigSums
import Definitions.hex_16.hex_84.Def_TG8_InnerLog
import Definitions.hex_49.hex_3b.Def_TG7_InnerSums
import Definitions.hex_93.hex_f8.Def_TG6c_Eta2DDBound
import Definitions.hex_c2.hex_f2.Def_TG6c2c_GBN
import Definitions.hex_a7.hex_7d.Def_TG6c2b_GBN
import Definitions.hex_6e.hex_35.Def_TG6c2a_GBN
import Definitions.hex_98.hex_77.Def_TG6c1_GridB
import Definitions.hex_71.hex_eb.Def_TG6b_Eta2DDTaylor
import Definitions.hex_ba.hex_fb.Def_TG6_Eta2DDExpand
import Definitions.hex_7f.hex_cb.Def_TG5_Eta2Fourier
import Definitions.hex_13.hex_46.Def_TG4_Fourier
import Definitions.hex_bc.hex_33.Def_TG3_Eta2
import Definitions.hex_3d.hex_61.Def_TG2_Circle
import Definitions.hex_fc.hex_18.Def_TG1_Base
open MeasureTheory
open scoped BigOperators Classical


open scoped BigOperators
open Finset

/-!
# Bridge: platform Helfgott definitions ↔ repository definitions

The platform ships its own `Helfgott.etaTwo`/`Helfgott.expSum`/`Helfgott.typeILog` (in
`Def_Helfgott_Smoothings`, `Def_Helfgott_WeightedCounting`, `Def_Helfgott_MinorArcTypeSums`),
while the already-published repository blocks define `TernaryGoldbach.e` (TG2_Circle),
`TernaryGoldbach.Helfgott.eta2` (TG3_Eta2) and `TernaryGoldbach.MinorArcs.typeILog`
(TG10_TypeI).  The lemmas below connect the two representations so that the platform's
statement of `typeI1_book` (which uses `Helfgott.typeILog`/`etaTwo`) can be reduced to the
repository's `typeI1_second` (which uses `TernaryGoldbach.MinorArcs.typeILog`).
-/

namespace Bridge

theorem etaTwo_eq_eta2 (t : ℝ) : Helfgott.etaTwo t = TernaryGoldbach.Helfgott.eta2 t := rfl

lemma etaTwo_eq_zero_of_one_le {t : ℝ} (h : 1 ≤ t) : Helfgott.etaTwo t = 0 := by
  rw [etaTwo_eq_eta2, TernaryGoldbach.Helfgott.eta2]
  have h0 : 0 < t := by linarith
  rw [if_pos h0]
  have hle : Real.log 2 ≤ |Real.log (2 * t)| := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log (by norm_num) (by linarith)
  rw [max_eq_right (by linarith), mul_zero]

theorem fourier_nsmul_coe (m : ℕ) (θ : ℝ) (n : ℤ) :
    fourier n ((m : ℕ) • (θ : AddCircle (1 : ℝ)))
      = TernaryGoldbach.e (θ * (m : ℝ) * (n : ℝ)) := by
  rw [← AddCircle.coe_nsmul, fourier_coe_apply]
  have h : ((m • θ : ℝ)) = (m : ℝ) * θ := by rw [nsmul_eq_mul]
  rw [h]
  unfold TernaryGoldbach.e
  congr 1
  push_cast
  ring

theorem fourier_coe_ofNat (m n : ℕ) (θ : ℝ) :
    fourier ((m * n : ℕ) : ℤ) (θ : AddCircle (1 : ℝ))
      = TernaryGoldbach.e (θ * (m : ℝ) * (n : ℝ)) := by
  rw [fourier_coe_apply]
  unfold TernaryGoldbach.e
  congr 1
  push_cast
  ring

theorem expSum_eq_sum {θ x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    Helfgott.expSum (fun n => if Odd n then
        ((Real.log (n : ℝ) : ℂ) * (((Helfgott.etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℝ) : ℂ)) else 0)
        ((m : ℕ) • (θ : AddCircle (1 : ℝ)))
      = ∑ n ∈ Icc 1 ⌊x⌋₊,
          (if Odd n then (Real.log n : ℂ) * TernaryGoldbach.e (θ * m * n) *
            (TernaryGoldbach.Helfgott.eta2 (m * n / x) : ℂ) else 0) := by
  unfold Helfgott.expSum
  set f : ℕ → ℂ := fun n =>
    (if Odd n then ((Real.log (n : ℝ) : ℂ) * (((Helfgott.etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℝ) : ℂ)) else 0) *
      fourier (n : ℤ) ((m : ℕ) • (θ : AddCircle (1 : ℝ))) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hsupp' : ∀ n ∉ Icc 1 ⌊x⌋₊, f n = 0 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact hf0
    · have hn' : ¬ (n ≤ ⌊x⌋₊) := fun h => hn (Finset.mem_Icc.2 ⟨by omega, h⟩)
      have hnlt : ⌊x⌋₊ < n := Nat.lt_of_not_le hn'
      have hxn : x < (n : ℝ) := by
        have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
          have : ⌊x⌋₊ + 1 ≤ n := by omega
          exact_mod_cast this
        linarith
      have hmn : x < ((m * n : ℕ) : ℝ) := by
        have h1 : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0 < m)
        linarith
      have hnx : 1 ≤ ((m * n : ℕ) : ℝ) / x := by
        rw [le_div_iff₀ hx]; linarith
      have heta := etaTwo_eq_zero_of_one_le hnx
      simp only [hf, heta, Complex.ofReal_zero, mul_zero, zero_mul, ite_self]
  rw [tsum_eq_sum (s := Icc 1 ⌊x⌋₊) hsupp']
  refine sum_congr rfl fun n hn => ?_
  by_cases hodd : Odd n
  · simp only [hf, hodd, if_true]
    rw [fourier_nsmul_coe, etaTwo_eq_eta2]
    push_cast
    ring
  · simp only [hf, hodd, if_false]
    ring

theorem typeILog_coe (θ x D : ℝ) (hx : 0 < x) :
    Helfgott.typeILog (θ : AddCircle (1 : ℝ)) x D = TernaryGoldbach.MinorArcs.typeILog θ x D := by
  unfold Helfgott.typeILog TernaryGoldbach.MinorArcs.typeILog
  refine sum_congr rfl fun m hm => ?_
  by_cases hodd : Odd m
  · simp only [hodd, if_true]
    have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
    rw [expSum_eq_sum hx hm1]
    push_cast
    ring
  · simp only [hodd, if_false]

theorem expSum_inner {θ x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    Helfgott.expSum (fun k => if Odd k then
        ((Helfgott.etaTwo (((m * k : ℕ) : ℝ) / x) : ℝ) : ℂ) else 0)
        ((m : ℕ) • (θ : AddCircle (1 : ℝ)))
      = ∑ k ∈ Icc 1 ⌊x⌋₊,
          (if Odd k then TernaryGoldbach.e (θ * m * k) *
            (TernaryGoldbach.Helfgott.eta2 (((m * k : ℕ) : ℝ) / x) : ℂ) else 0) := by
  unfold Helfgott.expSum
  set f : ℕ → ℂ := fun k =>
    (if Odd k then ((Helfgott.etaTwo (((m * k : ℕ) : ℝ) / x) : ℝ) : ℂ) else 0) *
      fourier (k : ℤ) ((m : ℕ) • (θ : AddCircle (1 : ℝ))) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hsupp' : ∀ k ∉ Icc 1 ⌊x⌋₊, f k = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hf0
    · have hk' : ¬ (k ≤ ⌊x⌋₊) := fun h => hk (Finset.mem_Icc.2 ⟨by omega, h⟩)
      have hklt : ⌊x⌋₊ < k := Nat.lt_of_not_le hk'
      have hxk : x < (k : ℝ) := by
        have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
          have : ⌊x⌋₊ + 1 ≤ k := by omega
          exact_mod_cast this
        linarith
      have hmk : x < ((m * k : ℕ) : ℝ) := by
        have h1 : (k : ℝ) ≤ ((m * k : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left k (by omega : 0 < m)
        linarith
      have hkx : 1 ≤ ((m * k : ℕ) : ℝ) / x := by
        rw [le_div_iff₀ hx]; linarith
      have heta := etaTwo_eq_zero_of_one_le hkx
      simp only [hf, heta, Complex.ofReal_zero, mul_zero, zero_mul, ite_self]
  rw [tsum_eq_sum (s := Icc 1 ⌊x⌋₊) hsupp']
  refine sum_congr rfl fun k hk => ?_
  by_cases hodd : Odd k
  · simp only [hf, hodd, if_true]
    rw [fourier_nsmul_coe, etaTwo_eq_eta2]
    push_cast
    ring
  · simp only [hf, hodd, if_false]
    ring

theorem typeI2_coe (θ x U V : ℝ) (hx : 0 < x) :
    Helfgott.typeI2 (θ : AddCircle (1 : ℝ)) x U V = TernaryGoldbach.MinorArcs.typeI2 θ x U V := by
  unfold Helfgott.typeI2 TernaryGoldbach.MinorArcs.typeI2
  refine sum_congr rfl fun v hv => ?_
  by_cases hoddv : Odd v
  · simp only [hoddv, if_true]
    refine congrArg (fun c => ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * c) ?_
    refine sum_congr rfl fun u hu => ?_
    by_cases hoddu : Odd u
    · simp only [hoddu, if_true]
      have hvu1 : 1 ≤ v * u := by exact Nat.mul_pos (mem_Icc.1 hv).1 (mem_Icc.1 hu).1
      rw [expSum_inner hx hvu1]
      congr 1
      refine sum_congr rfl fun x_1 hx1 => ?_
      by_cases hodd : Odd x_1
      · simp only [hodd, if_true]
        congr 1
        · congr 1
          rw [Nat.cast_mul]
          ring
        · congr 1
          rw [Nat.cast_mul]
          rw [Nat.cast_mul]
      · simp only [hodd, if_false]
    · simp only [hoddu, if_false]
  · simp only [hoddv, if_false]

end Bridge
open TernaryGoldbach.MinorArcs

open Real

theorem solution
    (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖Helfgott.typeILog α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)‖ ≤
      (0.0407 * Real.log (z ^ (1 / 3 : ℝ)) ^ 2 + 14.1 * Real.log (z ^ (1 / 3 : ℝ)) + 15.7) *
        (z ^ (1 / 3 : ℝ)) ^ 2 := by
  let T : ℝ := z ^ (1 / 3 : ℝ)
  have hz0 : 0 ≤ z := by linarith
  have hT3 : T ^ 3 = z := by
    dsimp [T]
    have h := (Real.rpow_mul hz0 (1 / 3 : ℝ) (3 : ℝ))
    rw [show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one] at h
    simpa using h.symm
  have hT0 : 0 < T := by
    dsimp [T]; exact Real.rpow_pos_of_pos (by linarith) _
  have hT6 : 6e6 ≤ T := by
    dsimp [T]
    have hT3le : (6e6 : ℝ) ^ 3 ≤ z := by
      have : (6e6 : ℝ) ^ 3 ≤ 2.16e20 := by norm_num
      linarith
    have h6pos : 0 < (6e6 : ℝ) := by norm_num
    have hzr : 0 < z := by linarith
    have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (6e6 : ℝ) ^ 3) hT3le (by norm_num : 0 ≤ (1 / 3 : ℝ))
    have h6cube : ((6e6 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 6e6 := by
      have := (Real.rpow_mul (by norm_num : 0 ≤ (6e6 : ℝ)) (3 : ℝ) (1 / 3 : ℝ))
      rw [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at this
      simpa using this.symm
    rwa [h6cube] at h
  -- Extract real representative θ of α.
  obtain ⟨θ, hθ⟩ := Quot.exists_rep α
  -- hθ : Quot.mk r θ = α, i.e. (θ : AddCircle) = α.
  -- From happrox: (θ:AddCircle)+(θ:AddCircle) = (a/q+δ/z : AddCircle).
  have hθadd : (θ + θ : AddCircle (1 : ℝ)) = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hθ.symm] at happrox
    exact happrox
  have hk : ∃ k : ℤ, 2 * θ - ((a : ℝ) / (q : ℝ) + δ / z) = k := by
    have h' := (QuotientAddGroup.eq_iff_sub_mem (N := AddSubgroup.zmultiples (1 : ℝ))).mp hθadd
    rw [AddSubgroup.mem_zmultiples_iff] at h'
    rcases h' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simpa [zsmul_eq_mul, two_mul] using hk.symm
  -- Rewrite δ/z as δ/(T^3), and 2θ = a/q + δ/z + k.
  have hδz : δ / z = δ / (T ^ 3) := by rw [hT3]
  have hApprox : Approx2 θ (T ^ 3) δ a q (Q2 T) := by
    refine ⟨hq1, hcop, ?_, ?_, ?_⟩
    · rcases hk with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hδz' : δ / (T ^ 3) = δ / z := hδz.symm
      rw [hδz']
      linarith
    · rw [hT3]
      -- |δ/(T^3)| ≤ 1/(q * Q2 T) ; z^(2/3) = T^2 ; Q2 T = z^(2/3)/349.
      have hz23 : z ^ (2 / 3 : ℝ) = T ^ 2 := by
        dsimp [T]
        have h := (Real.rpow_mul hz0 (1 / 3 : ℝ) (2 : ℝ))
        rw [show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num] at h
        simpa using h
      rw [show Q2 T = z ^ (2 / 3 : ℝ) / 349 by unfold Q2; rw [hz23]]
      exact hδ
    · -- (q:ℝ) ≤ Q2 T = z^(2/3)/349 ; hqQ
      have hz23 : z ^ (2 / 3 : ℝ) = T ^ 2 := by
        dsimp [T]
        have h := (Real.rpow_mul hz0 (1 / 3 : ℝ) (2 : ℝ))
        rw [show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num] at h
        simpa using h
      have hQ2 : Q2 T = z ^ (2 / 3 : ℝ) / 349 := by
        unfold Q2; rw [hz23]
      rw [hQ2]
      exact hqQ
  have hSecond : SecondCase T δ q := by
    rcases hcase with hc | hc
    · left
      dsimp [T] at hc ⊢
      exact hc
    · right
      rcases hc with ⟨hc1, hc2, hc3⟩
      refine ⟨?_, hc2, ?_⟩
      · dsimp [T] at hc1 ⊢; exact hc1
      · dsimp [T] at hc3 ⊢; exact hc3
  have hI := typeI1_second hT6 hApprox hSecond
  -- hI : ‖typeILog θ (T^3) (U2 T)‖ ≤ (0.0407*log T^2 + 14.1*log T + 15.7)*T^2
  -- Target : ‖typeILog α z (Nat.floor (1225 * z^(1/3)) : ℝ)‖ ≤ ...
  -- Bridge: typeILog_coe θ (T^3) (U2 T)
  have hT3pos : 0 < T ^ 3 := by positivity
  have hbridge := Bridge.typeILog_coe θ (T ^ 3) (U2 T) hT3pos
  -- hbridge : Helfgott.typeILog (θ:AddCircle) (T^3) (U2 T) = MinorArcs.typeILog θ (T^3) (U2 T)
  -- Want to rewrite target's typeILog α z ... to MinorArcs.typeILog θ (T^3) (U2 T).
  -- α = (θ:AddCircle), z = T^3, Nat.floor (1225*z^(1/3)) = U2 T.
  have hαθ : α = (θ : AddCircle (1 : ℝ)) := hθ.symm
  have hT3c : (T ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = T := by
    have hm := Real.rpow_mul (le_of_lt hT0) (3 : ℝ) (1 / 3 : ℝ)
    rw [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hm
    simpa [Real.rpow_natCast] using hm.symm
  have hU : Nat.floor (1225 * T) = U2 T := by
    dsimp [U2]
  have hUc : (Nat.floor (1225 * T) : ℝ) = (U2 T : ℝ) := by
    rw [hU]
  rw [hαθ] at ⊢
  rw [← hT3] at ⊢
  rw [hT3c] at ⊢
  rw [hUc] at ⊢
  rw [hbridge] at ⊢
  change ‖TernaryGoldbach.MinorArcs.typeILog θ (T ^ 3) (U2 T)‖ ≤
    (0.0407 * Real.log T ^ 2 + 14.1 * Real.log T + 15.7) * T ^ 2
  exact hI
