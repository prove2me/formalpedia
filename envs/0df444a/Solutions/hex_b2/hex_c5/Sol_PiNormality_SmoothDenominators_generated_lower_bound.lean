-- Prove2me | solution 1 for PiNormality.SmoothDenominators.generated_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:38:58.882756+00:00
-- url     : https://prove2.me/submissions/75e0c43e-abb8-4994-9b23-c53ec2c20b83

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_f6.hex_94.Thm_PiNormality_SmoothDenominators_covering
open Filter

namespace PiNormality.SmoothDenominators









theorem uniform_lower_bound (powerBound : ∀ b ≥ 2, RestrictedComparison.PowerDenominatorLowerBound b)
    (R : ℕ) {w : ℝ} (hw : 1 < w) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ B, 2 ≤ B → B ≤ R → ∀ p : ℤ,
      ((B ^ m : ℕ) : ℝ) ^ (-w) < |Real.pi - (p : ℝ) / (B ^ m : ℕ)| := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ B ∈ Finset.range (R+1), 2 ≤ B → ∀ p : ℤ,
        ((B ^ m : ℕ) : ℝ) ^ (-w) < |Real.pi - (p : ℝ) / (B ^ m : ℕ)| := by
    apply (Filter.eventually_all_finset _).mpr
    intro B hB
    by_cases hb : 2 ≤ B
    · filter_upwards [powerBound B hb w hw] with m hm using fun _ => hm
    · exact Filter.Eventually.of_forall fun _ hbad => (hb hbad).elim
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp h
  exact ⟨M, fun m hm B hb hBR => hM m hm B (Finset.mem_range.mpr (by omega)) hb⟩





end PiNormality.SmoothDenominators
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
open PiNormality.SmoothDenominators
open PiNormality.SmoothDenominators
theorem solution (powerBound : ∀ b ≥ 2, RestrictedComparison.PowerDenominatorLowerBound b)
    {S : Finset ℕ} (ha : ∀ i ∈ S, 2 ≤ i) {v : ℝ} (hv : 1 < v) :
    ∀ᶠ q : ℕ in atTop, Generated S q → ∀ p : ℤ, (q : ℝ) ^ (-v) < |Real.pi - (p : ℝ) / q| := by
  let P := ∏ i ∈ S, i
  have hp : 0 < P := Finset.prod_pos (fun i hi => by have := ha i hi; omega)
  have hp' : 0 < (P : ℝ) := by exact_mod_cast hp
  have hp0 : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  let w := (v+1)/2
  have hw : 1 < w := by dsimp [w]; linarith
  have hw0 : 0 < w := by linarith
  let δ := (v-w)/(2*w)
  have hd : 0 < δ := div_pos (by dsimp [w]; linarith) (by positivity)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, htK⟩ := exists_nat_gt (Real.log (P:ℝ) / (δ*Real.log 2))
  have hK0 : 0 < (K:ℝ) := (div_nonneg hp0 (mul_pos hd htwo).le).trans_lt htK
  have hK : 0 < K := by exact_mod_cast hK0
  have hcK := (div_lt_iff₀ (mul_pos hd htwo)).mp htK
  let R := P ^ K
  obtain ⟨M,hM⟩ := uniform_lower_bound powerBound R hw
  have hloglim : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_gt_atTop (R ^ M),
    hloglim.eventually (eventually_ge_atTop (Real.log (P:ℝ) / δ))] with q hq hlarge hlog
  intro hg p
  obtain ⟨e,he⟩ := hg
  let L := ∑ i ∈ S, e i
  let m := L/K + 1
  obtain ⟨B,hB0,hBR,hdiv,hupper,hlower⟩ := covering ha e hK
  rw [← he] at hdiv hupper hlower
  change q ∣ B ^ m at hdiv
  change B ≤ R at hBR
  change B ^ m ≤ q * P ^ m at hupper
  change 2 ^ L ≤ q at hlower
  have hQ : 0 < B ^ m := pow_pos hB0 _
  have hqQ : q ≤ B ^ m := Nat.le_of_dvd hQ hdiv
  have hB : 2 ≤ B := by
    by_contra! h
    have heq : B = 1 := by omega
    rw [heq, one_pow] at hqQ
    omega
  have hmM : M ≤ m := by
    by_contra! hm
    have hsmall := (Nat.pow_le_pow_left hBR m).trans (Nat.pow_le_pow_right (by omega : 0 < R) hm.le)
    omega
  have hqR : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hQR : 0 < ((B^m : ℕ):ℝ) := by exact_mod_cast hQ
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^L) (show (2:ℝ)^L ≤ q by exact_mod_cast hlower)
  rw [Real.log_pow] at hl
  have hu := Real.log_le_log hQR (show ((B^m : ℕ):ℝ) ≤ (q:ℝ)*P^m by exact_mod_cast hupper)
  rw [Real.log_mul hqR.ne' (pow_pos hp' _).ne', Real.log_pow] at hu
  have hmK : ((L/K : ℕ):ℝ) * K ≤ L := by exact_mod_cast Nat.div_mul_le_self L K
  have hc := (show Real.log (P:ℝ) ≤ K * (δ*Real.log 2) from hcK.le)
  have hcost := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (L/K))
  have hscale := mul_le_mul_of_nonneg_right hmK (mul_pos hd htwo).le
  have hscale' := mul_le_mul_of_nonneg_left hl hd.le
  have hadd : Real.log (P:ℝ) ≤ Real.log (q:ℝ)*δ := (div_le_iff₀ hd).mp hlog
  have hu' : Real.log ((B^m : ℕ):ℝ) ≤ (1+2*δ) * Real.log (q:ℝ) := by
    change _ ≤ _ + ((L/K+1:ℕ):ℝ)*_ at hu
    push_cast at hu
    rw [Nat.cast_pow]
    nlinarith only [hu,hcost,hscale,hscale',hadd]
  have heq : w*(1+2*δ) = v := by dsimp [δ]; field_simp; ring
  have hExp : (q:ℝ) ^ (-v) ≤ ((B^m:ℕ):ℝ) ^ (-w) := by
    rw [Real.rpow_def_of_pos hqR, Real.rpow_def_of_pos hQR, Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left hu' hw0.le
    rw [← mul_assoc, heq] at hh
    linarith
  obtain ⟨c,hc⟩ := hdiv
  have hc0 : 0 < c := by
    by_contra! hz
    have hc' : c = 0 := by omega
    rw [hc, hc', Nat.mul_zero] at hQ
    omega
  have hcR : (c:ℝ) ≠ 0 := (show 0 < (c:ℝ) by exact_mod_cast hc0).ne'
  have hfinal := hM m hmM B hB hBR (p*(c:ℤ))
  have he : ((p * (c : ℤ) : ℤ) : ℝ) / ((B ^ m : ℕ) : ℝ) = (p : ℝ) / q := by
    rw [hc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    field_simp
  rw [he] at hfinal
  exact hExp.trans_lt hfinal
