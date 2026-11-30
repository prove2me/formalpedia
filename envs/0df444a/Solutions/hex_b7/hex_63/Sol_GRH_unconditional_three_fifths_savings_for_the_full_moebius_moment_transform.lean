-- Prove2me | solution 1 for GRH.unconditional_three_fifths_savings_for_the_full_moebius_moment_transform
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T16:21:21.861574+00:00
-- url     : https://prove2.me/submissions/4fc849b3-5c27-45bf-a02a-f002c660e803

import Definitions.hex_37.hex_5d.Def_GRH_MaximalMoebius
import Definitions.hex_ac.hex_c9.Def_GRH_MoebiusCorrelation
import Theorems.hex_2c.hex_9e.Thm_GRH_summed_abel_bound_for_all_finite_dyadic_binomial_moments
import Theorems.hex_5d.hex_f7.Thm_GRH_unconditional_short_shift_band_for_the_moebius_correlation_energy
import Theorems.hex_a6.hex_fc.Thm_GRH_centered_moebius_three_fifths_bound_with_iterated_logarithm_loss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset GRH.BinomialMoebius GRH.MaximalMoebius GRH.MoebiusCorrelation

/- The weight comparisons below use the previously verified three-fifths proof,
https://prove2.me/submissions/b9fe8035-b1be-4ff9-b480-bb0cbe88f14b . -/
private noncomputable def vkShape (x : ℝ) := (x/(1+Real.log x))^(3/5:ℝ)

private theorem vkLogOne {x : ℝ} (hx : 1 ≤ x) : 1 ≤ 1+Real.log x := by
  linarith only [Real.log_nonneg hx]

private theorem vkBaseOne {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x/(1+Real.log x) := by
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  apply (le_div_iff₀ (show 0 < 1+Real.log x by linarith only [vkLogOne hx])).2
  linarith only [Real.log_le_sub_one_of_pos hp]

private theorem vkShapeOne {x : ℝ} (hx : 1 ≤ x) : 1 ≤ vkShape x :=
  Real.one_le_rpow (vkBaseOne hx) (by norm_num)

private theorem vkShapeLe {x : ℝ} (hx : 1 ≤ x) : vkShape x ≤ x := by
  have h := (Real.rpow_le_rpow_of_exponent_le (vkBaseOne hx) (by norm_num : (3/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  exact h.trans (div_le_self (le_trans zero_le_one hx) (vkLogOne hx))

private theorem vkShapeMono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : vkShape x ≤ vkShape y := by
  have hx0 : 0<x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0<y := hx0.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hx0.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx0.ne',one_mul] at hh
  apply Real.rpow_le_rpow (le_trans zero_le_one (vkBaseOne hx)) _ (by norm_num)
  rw [div_le_div_iff₀ (show 0<1+Real.log x by linarith only [vkLogOne hx]) (show 0<1+Real.log y by linarith only [vkLogOne (hx.trans hxy)])]
  nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hxy) (Real.log_nonneg hx)]

private theorem vkShapeRatio {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    vkShape y ≤ vkShape x*(y/x) := by
  have hx0 : 0<x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0<y := hx0.trans_le hxy
  have hD : 0<1+Real.log x := by linarith only [vkLogOne hx]
  have hrat : 1 ≤ y/x := (le_div_iff₀ hx0).2 (by linarith)
  have h : y/(1+Real.log y) ≤ (x/(1+Real.log x))*(y/x) := by
    calc _ ≤ y/(1+Real.log x) := div_le_div_of_nonneg_left hy0.le hD (by linarith only [Real.log_le_log hx0 hxy])
      _ = _ := by field_simp
  calc vkShape y ≤ ((x/(1+Real.log x))*(y/x))^(3/5:ℝ) :=
          Real.rpow_le_rpow (le_trans zero_le_one (vkBaseOne (hx.trans hxy))) h (by norm_num)
    _ = vkShape x*(y/x)^(3/5:ℝ) := Real.mul_rpow (le_trans zero_le_one (vkBaseOne hx)) (div_nonneg hy0.le hx0.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hrat (by norm_num : (3/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (le_trans zero_le_one (vkShapeOne hx))
private noncomputable def vkRadius (n : ℕ) := vkShape (GRH.LogarithmicMoebius.scale n)

private noncomputable def W (c : ℝ) (n : ℕ) := Real.exp (c*vkRadius n)
private theorem scaleOne (n : ℕ) : 1 ≤ GRH.LogarithmicMoebius.scale n := by
  unfold GRH.LogarithmicMoebius.scale
  linarith [Real.log_nonneg (by simp : (1:ℝ) ≤ (n:ℝ)+1)]

private theorem radiusOne (n : ℕ) : 1 ≤ vkRadius n := vkShapeOne (scaleOne n)
private theorem rpos (n : ℕ) : 0 < vkRadius n := lt_of_lt_of_le zero_lt_one (radiusOne n)

private theorem scaleMono {m n : ℕ} (h : m ≤ n) : GRH.LogarithmicMoebius.scale m ≤ GRH.LogarithmicMoebius.scale n :=
  add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) 1

private theorem radiusMono {m n : ℕ} (h : m ≤ n) : vkRadius m ≤ vkRadius n :=
  vkShapeMono (scaleOne m) (scaleMono h)

private theorem radiusCmp {n m : ℕ} (h : (n:ℝ)+1 ≤ 2*((m:ℝ)+1)^2) :
    vkRadius n ≤ 2*vkRadius m := by
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at l
  have sc : GRH.LogarithmicMoebius.scale n ≤ 2 * GRH.LogarithmicMoebius.scale m := by
    unfold GRH.LogarithmicMoebius.scale
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hsm : 0 < GRH.LogarithmicMoebius.scale m := lt_of_lt_of_le zero_lt_one (scaleOne m)
  have ht : GRH.LogarithmicMoebius.scale m ≤ 2*GRH.LogarithmicMoebius.scale m := by linarith
  calc vkRadius n ≤ vkShape (2*GRH.LogarithmicMoebius.scale m) := vkShapeMono (scaleOne n) sc
    _ ≤ vkShape (GRH.LogarithmicMoebius.scale m)*((2*GRH.LogarithmicMoebius.scale m)/GRH.LogarithmicMoebius.scale m) := vkShapeRatio (scaleOne m) ht
    _ = _ := by change _ = 2*vkShape (GRH.LogarithmicMoebius.scale m);field_simp

private theorem wp (c : ℝ) (n : ℕ) : 0 < W c n := Real.exp_pos _
private theorem rateMono {c d : ℝ} (h : c≤d) (n : ℕ) : W c n ≤ W d n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (rpos n).le)
private theorem indexMono {n m : ℕ} {c : ℝ} (hc : 0≤c) (hn : n≤ m) : W c n ≤ W c m :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (radiusMono hn) hc)
private theorem squareRootIndex (N : ℕ) : vkRadius N ≤ 2*vkRadius N.sqrt := by
  apply radiusCmp 
  have h : N+1 ≤ (N.sqrt+1)^2 := by simpa only [pow_two,Nat.succ_eq_add_one] using Nat.succ_le_of_lt (Nat.lt_succ_sqrt N)
  have hh : (N:ℝ)+1 ≤ ((N.sqrt:ℝ)+1)^2 := by exact_mod_cast h
  nlinarith only [hh,sq_nonneg ((N.sqrt:ℝ)+1)]

private theorem asRange {q : ℕ} (a : ZMod q) (N : ℕ) : GRH.LogarithmicMoebius.residue a N =
    ∑ n ∈ range (N+1), if (n:ZMod q)=a then (ArithmeticFunction.moebius n:ℝ) else 0 := by
  unfold GRH.LogarithmicMoebius.residue
  rw [show range (N+1)=insert 0 (Ioc 0 N) by ext n;simp,sum_insert (by simp)]
  simp

private theorem prefixCap {q : ℕ} (a : ZMod q) (m : ℕ) :
    ‖∑ n ∈ range m, classCoeff a n‖ ≤ m := by
  calc
    _ ≤ ∑ n ∈ range m, ‖classCoeff a n‖ := norm_sum_le .. 
    _ ≤ ∑ _ ∈ range m, (1:ℝ) := sum_le_sum (fun n _ => by
      unfold classCoeff
      split
      · rw [Complex.norm_intCast];exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
      · simp)
    _ = _ := by simp

private theorem prefixNorm {q : ℕ} (a : ZMod q) (n : ℕ) :
    ‖∑ k ∈ range (n+1), classCoeff a k‖ = |GRH.LogarithmicMoebius.residue a n| := by
  have he : (∑ k ∈ range (n+1), classCoeff a k)=((GRH.LogarithmicMoebius.residue a n:ℝ):ℂ) := by
    rw [asRange]
    push_cast
    apply sum_congr rfl
    intro k _
    by_cases h : (k:ZMod q)=a <;> simp [classCoeff,h]
  rw [he,Complex.norm_real,Real.norm_eq_abs]

private theorem adaptive {q : ℕ} (a : ZMod q) (c K : ℝ) (hc : 0≤c) (hK : 0≤K)
    (h : ∀ n, |GRH.LogarithmicMoebius.residue a n| * W c n ≤ K*((n:ℝ)+1)) (j L U : ℕ) :
    (∑ k ∈ range L, ‖moment (classCoeff a) j k‖) ≤ 8*(U:ℝ)+32*(scale j:ℝ)*(K/W c U) := by
  have hB : 0 ≤ K/W c U := div_nonneg hK (wp ..).le
  apply GRH.summed_abel_bound_for_all_finite_dyadic_binomial_moments _ j _ L _ _ (Nat.cast_nonneg _) hB
  intro m _
  cases m with
  | zero => simp
  | succ n =>
    by_cases hu : n<U
    · exact (prefixCap a _).trans (by
        have hn : ((n+1:ℕ):ℝ) ≤ U := by exact_mod_cast hu
        linarith only [hn,mul_nonneg hB (Nat.cast_nonneg (n+1))])
    · rw [prefixNorm,Nat.cast_succ]
      have comp := mul_le_mul_of_nonneg_left (indexMono hc (le_of_not_gt hu)) (abs_nonneg (GRH.LogarithmicMoebius.residue a n))
      have b := (le_div_iff₀ (wp c U)).mpr (comp.trans (h n))
      have eqn : K*((n:ℝ)+1)/W c U = (K/W c U)*((n:ℝ)+1) := by ring
      exact b.trans (eqn.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg U)))

private theorem weightCap {d : ℝ} (hd : d≤1/2) (D : ℕ) :
    W d D ≤ Real.exp (1/2)*Real.sqrt ((D:ℝ)+1) := by
  have b := mul_le_mul_of_nonneg_right hd (rpos D).le
  have u := vkShapeLe (scaleOne D)
  change vkRadius D ≤ 1+Real.log ((D:ℝ)+1) at u
  have pos : 0<(D:ℝ)+1 := by positivity
  change Real.exp (d*vkRadius D) ≤ _
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos pos,←Real.exp_add,Real.exp_le_exp]
  linarith only [u,b]

private theorem allRows (q : ℕ) [NeZero q] :
    ∃ d : ℝ, 0<d ∧ ∃ C : ℝ, 0≤C ∧ ∀ (a : ZMod q) (j L : ℕ),
      (∑ k ∈ range L, ‖moment (classCoeff a) j k‖) * endpointWeight d (scale j) ≤ C*(scale j:ℝ) := by
  obtain ⟨c,hc,K,hK,_,_,raw,_⟩ := GRH.centered_moebius_three_fifths_bound_with_iterated_logarithm_loss q
  let d := min (c/2) (1/2)
  have hd : 0<d := lt_min (by positivity) (by norm_num)
  let E := Real.exp (1/2)
  have he : 0<E := Real.exp_pos _
  refine ⟨d,hd,32*K+16*E,by positivity,?_⟩
  intro a j L
  let D := scale j
  let U := D.sqrt
  have hD : 1≤(D:ℝ) := by exact_mod_cast (Nat.one_le_two_pow (n:=j))
  have comp : W d D ≤ W c U := by
    apply Real.exp_le_exp.mpr
    have b := mul_le_mul_of_nonneg_left (squareRootIndex D) hd.le
    have h2 : 2*d≤c := by linarith only [min_le_left (c/2) (1/2:ℝ)]
    exact b.trans (by nlinarith only [mul_le_mul_of_nonneg_right h2 (rpos U).le])
  have sr : (U:ℝ) ≤ Real.sqrt ((D:ℝ)+1) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr
    have h : (U:ℝ)^2 ≤ D := by exact_mod_cast Nat.sqrt_le' D
    linarith
  have product : (U:ℝ)*W d D ≤ 2*E*(D:ℝ) := by
    have b := mul_le_mul sr (weightCap (min_le_right (c/2) (1/2:ℝ)) D) (wp d D).le (Real.sqrt_nonneg _)
    change (U:ℝ)*W d D ≤ Real.sqrt ((D:ℝ)+1)*(E*Real.sqrt ((D:ℝ)+1)) at b
    have sq := Real.sq_sqrt (show 0≤(D:ℝ)+1 by positivity)
    nlinarith only [b,congrArg (E*·) sq,mul_le_mul_of_nonneg_left hD he.le]
  have frac : (K/W c U)*W d D ≤ K := by
    refine (mul_le_mul_of_nonneg_left comp (div_nonneg hK (wp c U).le)).trans_eq ?_
    exact div_mul_cancel₀ K (wp c U).ne'
  have p := mul_le_mul_of_nonneg_right (adaptive a c K hc.le hK (raw a) j L U) (wp d D).le
  change (∑ k ∈ range L, ‖moment (classCoeff a) j k‖) * W d D ≤ (8*(U:ℝ)+32*(D:ℝ)*(K/W c U))*W d D at p
  change (∑ k ∈ range L, ‖moment (classCoeff a) j k‖) * W d D ≤ (32*K+16*E)*(D:ℝ)
  nlinarith only [p,product,mul_le_mul_of_nonneg_left frac (Nat.cast_nonneg D)]

theorem solution (q : ℕ) [NeZero q] :
    ∃ d : ℝ, 0<d ∧ ∃ C : ℝ, 0≤C ∧
      (∀ (a : ZMod q) (j L : ℕ),
        (∑ k ∈ range L, ‖moment (classCoeff a) j k‖)*endpointWeight d (scale j) ≤ C*(scale j:ℝ)) ∧
      ∀ j H : ℕ, |far q j H| ≤ ((unitClasses q).card:ℝ)*(C*(scale j:ℝ)/endpointWeight d (scale j))^2+
        4*(scale j:ℝ)*(2*(H:ℝ)+1) := by
  obtain ⟨d,hd,C,hC,U⟩ := allRows q
  refine ⟨d,hd,C,hC,U,?_⟩
  intro j H
  let B := C*(scale j:ℝ)/endpointWeight d (scale j)
  have hb (a : ZMod q) : (∑ k ∈ range (length j), ‖moment (classCoeff a) j k‖) ≤ B :=
    (le_div_iff₀ (wp d (scale j))).mpr (U a j _)
  have band := GRH.unconditional_short_shift_band_for_the_moebius_correlation_energy q j H
  have energyBound := band.1 (fun _ => B) (fun a _ => hb a)
  simp only [sum_const,nsmul_eq_mul] at energyBound
  have pos : 0≤energy q j := sum_nonneg (fun a _ => sum_nonneg (fun k _ => sq_nonneg _))
  have both := abs_le.mp band.2.2.1
  change |far q j H| ≤ ((unitClasses q).card:ℝ)*B^2+4*(scale j:ℝ)*(2*(H:ℝ)+1)
  apply abs_le.mpr
  constructor <;> linarith only [energyBound,pos,both.1,both.2]
