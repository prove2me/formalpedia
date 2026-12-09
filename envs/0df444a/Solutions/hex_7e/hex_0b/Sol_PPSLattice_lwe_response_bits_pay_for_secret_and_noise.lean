-- Prove2me | solution 1 for PPSLattice.lwe_response_bits_pay_for_secret_and_noise
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T00:49:43.792241+00:00
-- url     : https://prove2.me/submissions/bddc8959-a246-4aad-98e1-aa0f9c130370

import Definitions.hex_49.hex_6d.Def_PPSLattice_LWERegime
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option maxHeartbeats 2600000
open Filter

namespace PPSLattice.LWEPRG

def precision (n : ℕ) : ℕ := (n+2).size ^ 2

def noiseCut (n σ : ℕ) : ℕ := 2*σ^2 + precision n+1

def sampleCount (n : ℕ) : ℕ := (n+2)^2

def uniformWidth (n q : ℕ) : ℕ := q.size+precision n

def errorWidth (n σ : ℕ) : ℕ := 2*precision n+(2*noiseCut n σ+1).size

def outputWidth (n q : ℕ) : ℕ := q.size-precision n-1

/-- Precision is superlogarithmic, so even after multiplying by polynomially
many samples the dyadic approximation errors are asymptotically negligible. -/
theorem precision_error_negligible : NoisyOWMPC.Negligible
    (fun n => ((2:ℝ)⁻¹)^precision n) := by
  refine ⟨fun n => by positivity,?_⟩
  intro c hc
  let k := ⌈c⌉₊
  refine ⟨2^k,?_⟩
  intro n hn
  change 2^k ≤ n at hn
  have hk : k ≤ (n+2).size := (Nat.lt_size.mpr (hn.trans (Nat.le_add_right _ _))).le
  have h1 : 1 ≤ n := (Nat.one_le_pow _ _ (by decide)).trans hn
  have hR : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hpos : (0:ℝ) < n := by linarith
  have hcap : (n:ℝ) ≤ (2:ℝ)^(n+2).size := by
    exact_mod_cast (Nat.le_add_right n 2).trans (Nat.lt_size_self (n+2)).le
  calc
    ((2:ℝ)⁻¹)^precision n = 1/(((2:ℝ)^(n+2).size)^(n+2).size) := by
      simp [precision,pow_two,pow_mul,inv_pow,one_div]
    _ ≤ 1/(n:ℝ)^(n+2).size :=
      one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hcap _)
    _ = (n:ℝ)^(-((n+2).size:ℝ)) := by rw [Real.rpow_neg hpos.le,Real.rpow_natCast,one_div]
    _ ≤ (n:ℝ)^(-c) :=
      Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg ((Nat.le_ceil c).trans (by exact_mod_cast hk)))

private theorem size_le_log (n : ℕ) (h : 0 < n) :
    (n.size:ℝ) ≤ Real.log (n:ℝ)/Real.log 2+1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNat := Nat.lt_size.mp (show n.size-1 < n.size by
    have hh := Nat.size_pos.mpr h
    omega)
  have hCast : (2:ℝ)^(n.size-1) ≤ n := by exact_mod_cast hNat
  have hR := Real.log_le_log (by positivity) hCast
  rw [Real.log_pow] at hR
  have hSub : ((n.size-1:ℕ):ℝ) = (n.size:ℝ)-1 := by
    rw [Nat.cast_sub (Nat.size_pos.mpr h), Nat.cast_one]
  rw [hSub] at hR
  have hRatio := (le_div_iff₀ hlog).mpr hR
  linarith

private theorem size_eventually_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((n+2).size:ℝ) ≤ (n:ℝ)^δ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSmall := (isLittleO_log_rpow_atTop hδ).bound (show 0 < Real.log 2 / 4 by positivity)
  have hNat := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hSmall
  have hGrowth := ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hNat,hGrowth,eventually_ge_atTop (3:ℕ)] with n hs hg hn
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : (1:ℝ) ≤ n := by linarith
  change ‖Real.log (n:ℝ)‖ ≤ (Real.log 2/4)*‖(n:ℝ)^δ‖ at hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn1),
    abs_of_nonneg (Real.rpow_nonneg hn0.le _)] at hs
  change (2:ℝ) ≤ (n:ℝ)^δ at hg
  have ht := size_le_log (n+2) (by omega)
  have hlog2 := Real.log_le_log (show 0 < (n:ℝ)+2 by positivity)
    (show (n:ℝ)+2 ≤ (n:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hlog2
  have hcast : ((n+2:ℕ):ℝ) = (n:ℝ)+2 := by norm_cast
  rw [hcast] at ht
  have hu : Real.log ((n:ℝ)+2)/Real.log 2 ≤ (n:ℝ)^δ/2 := by
    apply (div_le_iff₀ hlog).mpr
    norm_num at hlog2
    nlinarith only [hlog2,hs]
  linarith

private theorem noiseCut_size_bound (σ : ℕ → ℕ) (hσ : ∃ c, ∀ n, σ n ≤ (n+2)^c) :
    ∃ C, ∀ n, (2*noiseCut n (σ n)+1).size ≤ C*(n+2).size := by
  obtain ⟨d,hd⟩ := hσ
  let C := 2*d+8
  refine ⟨C,fun n => ?_⟩
  have hn : n+2 < 2^(n+2).size := Nat.lt_size_self _
  have hs : 0 < C := by unfold C; omega
  have hbase : 2 ≤ n+2 := by omega
  have hσ' : σ n ^ 2 ≤ (n+2)^(2*d) := by
    rw [Nat.mul_comm 2 d,pow_mul]
    exact Nat.pow_le_pow_left (hd n) 2
  have hp : precision n ≤ (n+2)^2 :=
    Nat.pow_le_pow_left ((Nat.size_le.mpr ((Nat.lt_two_pow_self : n+2 < 2^(n+2))))) _
  let p := max (2*d) 2
  have hσp : σ n ^ 2 ≤ (n+2)^p := hσ'.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hpp : precision n ≤ (n+2)^p := hp.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have h9 : 9 ≤ (n+2)^4 := (show 9 ≤ (2:ℕ)^4 by decide).trans (Nat.pow_le_pow_left hbase 4)
  have h1 : 1 ≤ (n+2)^p := Nat.one_le_pow _ _ (by omega)
  have hsum : 2*noiseCut n (σ n)+1 ≤ (n+2)^C := by
    have hh : 2*noiseCut n (σ n)+1 ≤ 9*(n+2)^p := by unfold noiseCut; omega
    apply hh.trans
    calc
      _ ≤ (n+2)^4 * (n+2)^p := Nat.mul_le_mul_right _ h9
      _ = (n+2)^(4+p) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold p C; omega)
  apply Nat.size_le.mpr
  rw [Nat.mul_comm C (n+2).size,pow_mul]
  exact hsum.trans_lt (Nat.pow_lt_pow_left hn hs.ne')

private theorem modulus_bits_large {ε : ℝ} {q χ : ℕ → ℕ}
    (h : LWERegime ε q χ) (n : ℕ) : (n:ℝ)^ε < ((q n).size:ℝ) := by
  have hχ : (1:ℝ) ≤ χ n := by exact_mod_cast h.2.1 n
  have hRatio : (2:ℝ)^((n:ℝ)^ε) ≤ (q n : ℝ) / (χ n : ℝ) := h.2.2.2.1 n
  have hq : (q n : ℝ) / (χ n : ℝ) ≤ q n :=
    div_le_self (by positivity) hχ
  have hPow : ((q n : ℕ):ℝ) < (2:ℝ)^((q n).size:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.lt_size_self (q n)
  by_contra h'
  exact (not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_not_gt h')))
    ((hRatio.trans hq).trans_lt hPow)

/-- The modulus leaves enough unused width for the secret and finite Gaussian
tickets. The bound accounts for the original raw matrix blocks on both sides. -/
theorem eventually_width_margin {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ}
    (h : LWERegime ε q χ) :
    ∀ᶠ n : ℕ in atTop, 16*(precision n+(2*noiseCut n (χ n)+1).size+2) ≤ (q n).size := by
  obtain ⟨C,hC⟩ := noiseCut_size_bound χ h.2.2.1
  have hδ : 0 < ε/4 := by positivity
  have h2δ : 0 < ε/2 := by positivity
  have hBig := ((tendsto_rpow_atTop h2δ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop ((16:ℝ)*(C+3)))
  filter_upwards [size_eventually_le_rpow hδ,hBig,eventually_ge_atTop (1:ℕ)] with n hs hB hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  let z : ℝ := (n:ℝ)^(ε/4)
  have hz : 1 ≤ z := Real.one_le_rpow hnR hδ.le
  have hz2 : (n:ℝ)^(ε/2) = z^2 := by
    unfold z
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  change (16:ℝ)*(C+3) ≤ (n:ℝ)^(ε/2) at hB
  rw [hz2] at hB
  have hnε : (n:ℝ)^ε = z^2*z^2 := by
    rw [← hz2,← Real.rpow_add (by positivity)]
    congr 1
    ring
  have hPrec : ((precision n : ℕ):ℝ) ≤ z^2 := by
    unfold precision
    push_cast
    exact pow_le_pow_left₀ (by positivity) hs _
  have hCut : (((2*noiseCut n (χ n)+1).size:ℕ):ℝ) ≤ (C:ℝ)*z := by
    have ht : (((2*noiseCut n (χ n)+1).size:ℕ):ℝ) ≤ C*((n+2).size:ℝ) := by exact_mod_cast hC n
    exact ht.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hq := modulus_bits_large h n
  rw [hnε] at hq
  have hzsq : 1 ≤ z^2 := one_le_pow₀ hz
  have hCut' : (((2*noiseCut n (χ n)+1).size:ℕ):ℝ) ≤ (C:ℝ)*z^2 :=
    hCut.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have hcalc : (16:ℝ)*((precision n:ℝ)+((2*noiseCut n (χ n)+1).size:ℝ)+2) ≤ (q n).size := by
    calc
      _ ≤ (16:ℝ)*(C+3)*z^2 := by nlinarith only [hPrec,hCut',hzsq]
      _ ≤ z^2*z^2 := mul_le_mul_of_nonneg_right hB (by positivity)
      _ ≤ _ := hq.le
  exact_mod_cast hcalc

theorem sampleCount_output_surplus (n q σ : ℕ)
    (h : 16*(precision n+(2*noiseCut n σ+1).size+2) ≤ q.size) :
    uniformWidth n q * n + errorWidth n σ * sampleCount n + 1 ≤
      outputWidth n q * sampleCount n := by
  let b := uniformWidth n q
  let e := errorWidth n σ
  let w := outputWidth n q
  let m := sampleCount n
  have hb : b ≤ 2*q.size := by unfold b uniformWidth; omega
  have hwe : e ≤ w := by unfold e w errorWidth outputWidth; omega
  have hw : q.size ≤ 2*(w-e) := by unfold e w errorWidth outputWidth; omega
  have hm : 4*n+2 ≤ m := by unfold m sampleCount; nlinarith
  have hq : 1 ≤ q.size := by omega
  have hBudget : 2*(b*n+1) ≤ 2*((w-e)*m) := calc
    _ ≤ (4*n+2)*q.size := by
      have hu := Nat.mul_le_mul_right n hb
      simp only [Nat.add_mul,Nat.mul_assoc] at hu ⊢
      rw [Nat.mul_comm q.size n] at hu
      omega
    _ ≤ m*q.size := Nat.mul_le_mul_right _ hm
    _ ≤ m*(2*(w-e)) := Nat.mul_le_mul_left _ hw
    _ = 2*((w-e)*m) := by ac_rfl
  have hRest : b*n+1 ≤ (w-e)*m := by omega
  have hx : (w-e)*m + e*m = w*m := by rw [← Nat.add_mul,Nat.sub_add_cancel hwe]
  change b*n+e*m+1 ≤ w*m
  omega

end PPSLattice.LWEPRG

theorem solution {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ}
    (h : PPSLattice.LWERegime ε q χ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let r := (n+2).size^2
      let b := (q n).size+r
      let T := 2*(χ n)^2+r+1
      let e := 2*r+(2*T+1).size
      let w := (q n).size-r-1
      let m := (n+2)^2
      b*n + e*m + 1 ≤ w*m := by
  filter_upwards [PPSLattice.LWEPRG.eventually_width_margin hε h] with n hn
  exact PPSLattice.LWEPRG.sampleCount_output_surplus n (q n) (χ n) hn
