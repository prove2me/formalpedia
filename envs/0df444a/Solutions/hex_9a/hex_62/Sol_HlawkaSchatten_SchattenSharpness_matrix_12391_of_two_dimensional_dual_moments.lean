-- Prove2me | solution 1 for HlawkaSchatten.SchattenSharpness.matrix_12391_of_two_dimensional_dual_moments
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-18T01:20:40.780141+00:00
-- url     : https://prove2.me/submissions/0f603f9c-0b50-4842-b4d7-b60cc32bc20c

import Theorems.hex_de.hex_6e.Thm_HlawkaSchatten_SchattenSharpness_hlawka_12391_from_two_binary_estimates
import Theorems.hex_7a.hex_ce.Thm_HlawkaSchatten_SchattenSharpness_spectral_coupling_four
import Theorems.hex_5b.hex_15.Thm_HlawkaSchatten_SchattenSharpness_schatten_column_support
import Definitions.hex_75.hex_e3.Def_HlawkaSchatten_SchattenNorm
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option autoImplicit false
set_option maxHeartbeats 1600000

open HlawkaSchatten
open scoped RealInnerProductSpace

open HlawkaSchatten.SchattenSharpness

private theorem spectral_norm_p (p : ℝ) (hp : 4 ≤ p) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (A : H →ₗ[ℝ] H) (u : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (x : Fin (Module.finrank ℝ H) → ℝ) (ha : ∀ i, A (u i) = x i • u i) :
    schattenPNorm p A = (∑ i, |x i| ^ p) ^ (1/p) := by
  refine le_antisymm ?_ ?_
  · have up := spectral_coupling_four p hp H A 0 u u x (fun _ => 0) ha (by simp)
    simp only [add_zero,← Finset.sum_mul,u.sum_sq_inner_left,u.norm_eq_one,one_pow,one_mul] at up
    exact up
  · simpa only [ha,norm_smul,Real.norm_eq_abs,u.norm_eq_one,mul_one] using
      (schatten_column_support p (by linarith) H).1 u A

private theorem mix_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (X Y : H →ₗ[ℝ] H)
    (u v : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (x y : Fin (Module.finrank ℝ H) → ℝ)
    (hu : ∀ i, X (u i) = x i • u i) (hv : ∀ j, Y (v j) = y j • v j)
    (a b : ℝ) :
    (schattenPNorm 256 (a • X+b • Y))^(256:ℝ) ≤
     ∑ i, ∑ j, ⟪u i,v j⟫ ^ 2 * |a*x i + b*y j| ^ (256:ℝ) := by
  have up := spectral_coupling_four 256 (by norm_num) H (a • X) (b • Y) u v
    (fun i => a*x i) (fun j => b*y j)
    (fun i => by rw [LinearMap.smul_apply,hu,mul_smul])
    (fun j => by rw [LinearMap.smul_apply,hv,mul_smul])
  have hn : 0 ≤ schattenPNorm 256 (a • X+b • Y) :=
    Real.rpow_nonneg (singularValuePowerSum_nonneg _ _) _
  have out := Real.rpow_le_rpow hn up (by norm_num : (0:ℝ) ≤ 256)
  rw [one_div,Real.rpow_inv_rpow (by positivity) (by norm_num : (256:ℝ) ≠ 0)] at out
  exact out

private theorem mix_axis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (X : H →ₗ[ℝ] H)
    (u : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (x : Fin (Module.finrank ℝ H) → ℝ)
    (hu : ∀ i, X (u i) = x i • u i) :
    schattenPNorm 256 X ^ (256:ℝ) = ∑ i, |x i| ^ (256:ℝ) := by
  rw [spectral_norm_p 256 (by norm_num) H X u x hu,one_div,
     Real.rpow_inv_rpow (by positivity) (by norm_num : (256:ℝ) ≠ 0)]

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem bias_chord {A : ℝ} (hA : 0 < A) (k : ℕ) (hk : k ≤ 256) :
    A^k ≤ (k:ℝ)/256 * A^(256:ℕ) + (1 - (k:ℝ)/256) := by
  have ht : 0 ≤ (k:ℝ)/256 := by positivity
  have hs : 0 ≤ 1 - (k:ℝ)/256 := by
    have hk' : (k:ℝ) ≤ 256 := by exact_mod_cast hk
    linarith
  have h := convexOn_exp.2
    (Set.mem_univ (((256:ℕ):ℝ) * Real.log A)) (Set.mem_univ (0:ℝ))
    ht hs (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  rw [show (k:ℝ)/256 * (((256:ℕ):ℝ) * Real.log A) = (k:ℝ) * Real.log A by
        norm_num; ring,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hA] at h
  exact h

private theorem bias_moment {A B a : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : 0 ≤ a) (hb : 0 ≤ 1-a)
    (hm : a*A^(256:ℕ)+(1-a)*B^(256:ℕ) ≤ 1) (k : ℕ) (hk : k ≤ 256) :
    a*A^k+(1-a)*B^k ≤ 1 := by
  have ht : 0 ≤ (k:ℝ)/256 := by positivity
  linarith only [mul_le_mul_of_nonneg_left (bias_chord hA k hk) ha,
    mul_le_mul_of_nonneg_left (bias_chord hB k hk) hb, mul_le_mul_of_nonneg_left hm ht]

private theorem bias_expand {n : ℕ} (hn : Even n) {A B a : ℝ}
    (hm : ∀ k : ℕ, k ≤ n → a*A^k+(1-a)*B^k ≤ 1) (u v : ℝ) :
    a*((A*v+u)^n+(-(A*v)+u)^n) + (1-a)*((B*v+u)^n+(-(B*v)+u)^n) ≤
      (v+u)^n+(-v+u)^n := by
  simp only [add_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.even_or_odd k with he | ho
  · have hnk : Even (n-k) := (Nat.even_sub hkn).mpr (iff_of_true hn he)
    have hp := mul_nonneg (mul_nonneg (he.pow_nonneg v) (hnk.pow_nonneg u))
      (Nat.cast_nonneg (α := ℝ) (n.choose k))
    simp only [he.neg_pow, mul_pow]
    linarith only [mul_le_mul_of_nonneg_right (hm k hkn) hp]
  · simp only [ho.neg_pow]
    ring_nf
    exact le_rfl

private theorem bias_scalar (x y : ℝ) :
    (0.41537:ℝ) * (|((1:ℝ)+0.76/512)*x - (0.76/512:ℝ)*y|^(256:ℝ) +
      |((1:ℝ)+0.76/512)*y - (0.76/512:ℝ)*x|^(256:ℝ)) +
    (1-(0.41537:ℝ)) * (|((1:ℝ)-1.64/512)*x + (1.64/512:ℝ)*y|^(256:ℝ) +
      |((1:ℝ)-1.64/512)*y + (1.64/512:ℝ)*x|^(256:ℝ)) ≤
      |x|^(256:ℝ) + |y|^(256:ℝ) := by
  have he : Even (256:ℕ) := by exact even_two_mul 128
  have c := bias_moment (A := 1+0.76/256) (B := 1-1.64/256) (a := 0.41537)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := bias_expand he c ((x+y)/2) ((x-y)/2)
  rw [show (256:ℝ) = ((256:ℕ):ℝ) by norm_num]
  simp only [Real.rpow_natCast, he.pow_abs]
  rw [show (1+0.76/256)*((x-y)/2)+(x+y)/2 = (1+0.76/512)*x - (0.76/512)*y by ring,
      show -((1+0.76/256)*((x-y)/2))+(x+y)/2 = (1+0.76/512)*y - (0.76/512)*x by ring,
      show (1-1.64/256)*((x-y)/2)+(x+y)/2 = (1-1.64/512)*x + (1.64/512)*y by ring,
      show -((1-1.64/256)*((x-y)/2))+(x+y)/2 = (1-1.64/512)*y + (1.64/512)*x by ring,
      show (x-y)/2+(x+y)/2 = x by ring,
      show -((x-y)/2)+(x+y)/2 = y by ring] at h
  exact h

private theorem primal_256 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (X Y : H →ₗ[ℝ] H) (hX : X.IsSymmetric) (hY : Y.IsSymmetric) :
    (0.41537 : ℝ) * (schattenPNorm 256 (((1:ℝ)+0.76/512) • X - (0.76/512:ℝ) • Y)^(256:ℝ) +
                     schattenPNorm 256 (((1:ℝ)+0.76/512) • Y - (0.76/512:ℝ) • X)^(256:ℝ)) +
    (1-(0.41537 : ℝ)) * (schattenPNorm 256 (((1:ℝ)-1.64/512) • X + (1.64/512:ℝ) • Y)^(256:ℝ) +
                          schattenPNorm 256 (((1:ℝ)-1.64/512) • Y + (1.64/512:ℝ) • X)^(256:ℝ)) ≤
    schattenPNorm 256 X ^ (256:ℝ) + schattenPNorm 256 Y ^ (256:ℝ) := by
  let u := hX.eigenvectorBasis rfl
  let v := hY.eigenvectorBasis rfl
  let x := hX.eigenvalues rfl
  let y := hY.eigenvalues rfl
  have hu : ∀ i, X (u i) = x i • u i := hX.apply_eigenvectorBasis rfl
  have hv : ∀ j, Y (v j) = y j • v j := hY.apply_eigenvectorBasis rfl
  let I := Fin (Module.finrank ℝ H)
  let W (i j : I) := ⟪u i,v j⟫ ^ 2
  let L (f : ℝ → ℝ → ℝ) := ∑ i, ∑ j, W i j * f (x i) (y j)
  let a : ℝ := 0.76/512
  let b : ℝ := 1.64/512
  let h : ℝ := 0.41537
  have up (c d : ℝ) : schattenPNorm 256 (c • X+d • Y)^(256:ℝ) ≤
      L (fun r s => |c*r+d*s|^(256:ℝ)) := mix_bound X Y u v x y hu hv c d
  have rev (c d : ℝ) : schattenPNorm 256 (c • Y+d • X)^(256:ℝ) ≤
      L (fun r s => |c*s+d*r|^(256:ℝ)) := by
    rw [add_comm]
    simpa only [add_comm] using up d c
  have a₁ : schattenPNorm 256 ((1+a) • X-a • Y)^(256:ℝ) ≤
      L (fun r s => |(1+a)*r-a*s|^(256:ℝ)) := by
    simpa only [neg_smul,neg_mul,sub_eq_add_neg] using up (1+a) (-a)
  have a₂ : schattenPNorm 256 ((1+a) • Y-a • X)^(256:ℝ) ≤
      L (fun r s => |(1+a)*s-a*r|^(256:ℝ)) := by
    simpa only [neg_smul,neg_mul,sub_eq_add_neg] using rev (1+a) (-a)
  have rows (i) : ∑ j, W i j = 1 := by simp [W,I,v.sum_sq_inner_left]
  have cols (j) : ∑ i, W i j = 1 := by simp [W,I,u.sum_sq_inner_right]
  have ex : L (fun r _ => |r|^(256:ℝ)) = schattenPNorm 256 X ^ (256:ℝ) := by
    rw [mix_axis X u x hu]
    unfold L
    simp_rw [← Finset.sum_mul, rows, one_mul]
    rfl
  have ey : L (fun _ s => |s|^(256:ℝ)) = schattenPNorm 256 Y ^ (256:ℝ) := by
    rw [mix_axis Y v y hv]
    unfold L
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, cols, one_mul]
    rfl
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add a₁ a₂) (by norm_num [h] : 0 ≤ h))
    (mul_le_mul_of_nonneg_left (add_le_add (up (1-b) b) (rev (1-b) b))
      (by norm_num [h] : 0 ≤ 1-h))).trans ?_
  rw [← ex,← ey]
  unfold L
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ W i j := sq_nonneg _
  have result := mul_le_mul_of_nonneg_left (bias_scalar (x i) (y j)) h0
  unfold h a b
  linarith only [result]

set_option autoImplicit false
set_option maxHeartbeats 1600000

open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem binary_root_lo {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h : a^255 ≤ x) : a ≤ x^(1/255:ℝ) := by
  apply (pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hx _) (show (255:ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hx]
  norm_num
  exact h

private theorem binary_root_hi {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h : x ≤ a^255) : x^(1/255:ℝ) ≤ a := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) ha (show (255:ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hx]
  norm_num
  exact h

private theorem binary_nine_lo : (1.00865379643 : ℝ) ≤ (9:ℝ)^(1/255:ℝ) := by
  apply binary_root_lo <;> norm_num

private theorem bias_root_nine : (742.018 : ℝ) ≤ 735.652*(9:ℝ)^(1/255:ℝ) := by
  linarith only [binary_nine_lo]

private theorem binary_q_split {x : ℝ} (h : 0 < x) :
    x^(256/255:ℝ) = x^(1/255:ℝ) * x := by
  rw [show (256/255 : ℝ) = 1/255+1 by norm_num, Real.rpow_add_one h.ne']

private theorem binary_near_numeric :
    let e := (1/255 : ℝ)
    let D := (9:ℝ)^(256/255:ℝ) + 742.018
    let R := (742.018:ℝ)*(1/2:ℝ)^e
    let a := (0.000492:ℝ)
    let b := (0.000493:ℝ)
    let h := fun z : ℝ => (10-z)^e + 10*(1-10*z)^e
    0 ≤ R-D*a^e-h 0 ∧
    R*(1+e*a)-D*a^e-h b ≤ 0.005 ∧
    R*(1+e*b)-D*b^e-h 0.002 ≤ 0 ∧
    R*(1+e*0.002)-D*(0.002:ℝ)^e-h 0.08 ≤ 0 ∧
    R*(1+e*0.08)-D*(0.08:ℝ)^e-h 0.1 ≤ 0 ∧
    (10-a)^(256/255:ℝ)+(1-10*a)^(256/255:ℝ)-D*(1+a^(256/255:ℝ))+
       R*(1+a)^(256/255:ℝ) ≤ -0.000001 := by
  intro e D R a b h
  have e9hi : (9:ℝ)^e ≤ 1.00865379644 := by
    apply binary_root_hi <;> norm_num
  have dlo : 1.00865379643*9 + 742.018 ≤ D := by
    dsimp only [D]
    rw [binary_q_split (by norm_num)]
    linarith only [binary_nine_lo]
  have dhi : D ≤ 1.00865379644*9 + 742.018 := by
    dsimp only [D]
    rw [binary_q_split (by norm_num)]
    linarith only [e9hi]
  have hlo : (0.99728546678:ℝ) ≤ (1/2:ℝ)^e := by
    apply binary_root_lo <;> norm_num
  have hhi : (1/2:ℝ)^e ≤ 0.99728546679 := by
    apply binary_root_hi <;> norm_num
  have rlo : 742.018*0.99728546678 ≤ R := by
    dsimp only [R]
    linarith only [hlo]
  have rhi : R ≤ 742.018*0.99728546679 := by
    dsimp only [R]
    linarith only [hhi]
  have alo : (0.97057100755:ℝ) ≤ a^e := by
    apply binary_root_lo <;> norm_num [a]
  have ahi : a^e ≤ (0.97057100756:ℝ) := by
    apply binary_root_hi <;> norm_num [a]
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  have dpos : 0 ≤ D := le_trans (by norm_num) dlo
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have upper : (10:ℝ)^e ≤ 1.00907064 := by
      apply binary_root_hi <;> norm_num
    simp only [h, sub_zero, mul_zero, Real.one_rpow]
    have md := mul_le_mul dhi ahi (by positivity) (by norm_num)
    dsimp only [a,e] at upper md ⊢
    linarith only [rlo, upper, md]
  · have h₁ : (1.00907044:ℝ) ≤ (10-b)^e := by
      apply binary_root_lo <;> norm_num [b]
    have h₂ : (0.99998061:ℝ) ≤ (1-10*b)^e := by
      apply binary_root_lo <;> norm_num [b]
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*a by unfold e; positivity)
    have md := mul_le_mul dlo alo (by norm_num) dpos
    dsimp only [a,e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have h₁ : (1.00906984:ℝ) ≤ (10-0.002:ℝ)^e := by
      apply binary_root_lo <;> norm_num
    have h₂ : (0.99992077:ℝ) ≤ (1-10*0.002:ℝ)^e := by
      apply binary_root_lo <;> norm_num
    have bl : (0.97057873:ℝ) ≤ b^e := by
      apply binary_root_lo <;> norm_num [b]
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*b by unfold e; positivity)
    have md := mul_le_mul dlo bl (by norm_num) dpos
    dsimp only [b,e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have h₁ : (1.00903885:ℝ) ≤ (10-0.08:ℝ)^e := by
      apply binary_root_lo <;> norm_num
    have h₂ : (0.99370835:ℝ) ≤ (1-10*0.08:ℝ)^e := by
      apply binary_root_lo <;> norm_num
    have ll : (0.97592356:ℝ) ≤ (0.002:ℝ)^e := by
      apply binary_root_lo <;> norm_num
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*0.002 by norm_num [e])
    have md := mul_le_mul dlo ll (by norm_num) dpos
    dsimp only [e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have h₁ : (1.00903086:ℝ) ≤ (10-0.1:ℝ)^e := by
      apply binary_root_lo <;> norm_num
    have h₂ : (0:ℝ) ≤ (1-10*0.1:ℝ)^e :=
      Real.rpow_nonneg (by norm_num) _
    have ll : (0.99014407:ℝ) ≤ (0.08:ℝ)^e := by
      apply binary_root_lo <;> norm_num
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*0.08 by norm_num [e])
    have md := mul_le_mul dlo ll (by norm_num) dpos
    dsimp only [e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have hu : (10-a)^e ≤ 1.00907044191 := by
      apply binary_root_hi <;> norm_num [a]
    have hv : (1-10*a)^e ≤ 0.99998065845 := by
      apply binary_root_hi <;> norm_num [a]
    have hw : (1+a)^e ≤ 1.00000192894 := by
      apply binary_root_hi <;> norm_num [a]
    have pa : 0 < 10-a := by norm_num [a]
    have pb : 0 < 1-10*a := by norm_num [a]
    have pc : 0 < 1+a := by positivity
    rw [binary_q_split pa, binary_q_split pb, binary_q_split ha, binary_q_split pc]
    have mu := mul_le_mul_of_nonneg_right hu pa.le
    have mv := mul_le_mul_of_nonneg_right hv pb.le
    have mr := mul_le_mul rhi (mul_le_mul_of_nonneg_right hw pc.le)
      (by positivity) (by norm_num)
    have md := mul_le_mul dlo (add_le_add (le_refl (1:ℝ))
      (mul_le_mul_of_nonneg_right alo ha.le)) (by positivity) dpos
    dsimp only [e,a] at mu mv mr md ⊢
    linarith only [mu,mv,mr,md]

private theorem near_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (256/255:ℝ)*x^(1/255:ℝ)*(y-x) ≤ y^(256/255:ℝ)-x^(256/255:ℝ) := by
  have h : Real.HolderConjugate 256 (256/255) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have b := Real.young_inequality_of_nonneg (Real.rpow_nonneg hx (1/255)) hy h
  rw [← Real.rpow_mul hx, show ((1/255:ℝ)*256) = 256/255 by norm_num] at b
  have c : x^(1/255:ℝ)*x = x^(256/255:ℝ) := by
    rw [← Real.rpow_add_one' hx (show ((1/255:ℝ)+1) ≠ 0 by norm_num)]
    norm_num
  linarith only [b,c]

private theorem near_root {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.1) :
    4*(1/255:ℝ)*(y-x) ≤ y^(1/255:ℝ)-x^(1/255:ℝ) := by
  have hy0 := hx.trans hxy
  have h : Real.HolderConjugate 255 (255/254) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have b := Real.young_inequality_of_nonneg (Real.rpow_nonneg hx (1/255))
    (Real.rpow_nonneg hy0 (254/255)) h
  rw [← Real.rpow_mul hx, ← Real.rpow_mul hy0,
    show (1/255:ℝ)*255=1 by norm_num, show (254/255:ℝ)*(255/254)=1 by norm_num,
    Real.rpow_one, Real.rpow_one] at b
  have c : y^(1/255:ℝ)*y^(254/255:ℝ) = y := by
    rw [← Real.rpow_add' hy0 (show (1/255:ℝ)+254/255 ≠ 0 by norm_num),
      show (1/255:ℝ)+254/255 = 1 by norm_num, Real.rpow_one]
  have m : y^(254/255:ℝ) ≤ 1/4 := by
    have l := rpow_one_add_le_one_add_mul_self (show -1 ≤ y-1 by linarith)
      (show (0:ℝ) ≤ 254/255 by norm_num) (by norm_num)
    rw [show 1+(y-1)=y by ring] at l
    linarith
  have pos := sub_nonneg.mpr (Real.rpow_le_rpow hx hxy (by norm_num : (0:ℝ) ≤ 1/255))
  linarith only [b,c,mul_le_mul_of_nonneg_left m pos]

private theorem near_increment {l x y : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 0.1) :
    (256/255:ℝ)*(l^(1/255:ℝ)+(1/255:ℝ)*(y-l))*(y-x) ≤
      y^(256/255:ℝ)-x^(256/255:ℝ) := by
  have hx := hl.trans hlx
  have hm : 0 ≤ (x+y)/2 := by linarith
  have r := near_root hl (show l ≤ (x+y)/2 by linarith) (by linarith)
  have t := Real.rpow_le_rpow hl hlx (show (0:ℝ) ≤ 1/255 by norm_num)
  have c : l^(1/255:ℝ)+(1/255:ℝ)*(y-l) ≤ (x^(1/255:ℝ)+((x+y)/2)^(1/255:ℝ))/2 :=
    by linarith only [r,t,hlx]
  linarith only [near_tangent hx hm, near_tangent hm (hx.trans hxy),
    mul_le_mul_of_nonneg_right c (sub_nonneg.mpr hxy)]

private noncomputable def near_fun (D R z : ℝ) : ℝ :=
  (10-z)^(256/255:ℝ)+(1-10*z)^(256/255:ℝ)-D*(1+z^(256/255:ℝ))+
    R*(1+z)^(256/255:ℝ)

private theorem near_step {D R l r b x y : ℝ} (hR : 0 ≤ R) (hD : R ≤ D)
    (hl : 0 ≤ l) (hlx : l ≤ x) (hxy : x ≤ y) (hyr : y ≤ r) (hr : r ≤ 0.1)
    (hs : R*(1+(1/255:ℝ)*l)-D*l^(1/255:ℝ)-
      ((10-r)^(1/255:ℝ)+10*(1-10*r)^(1/255:ℝ)) ≤ b) :
    near_fun D R y ≤ near_fun D R x + (256/255:ℝ)*b*(y-x) := by
  have hx := hl.trans hlx
  have hy := hx.trans hxy
  have hem : (0:ℝ) ≤ 1/255 := by norm_num
  have h1 := near_tangent (show 0 ≤ 10-y by linarith) (show 0 ≤ 10-x by linarith)
  have h2 := near_tangent (show 0 ≤ 1-10*y by linarith) (show 0 ≤ 1-10*x by linarith)
  have t1 := Real.rpow_le_rpow (show 0 ≤ 10-r by linarith)
    (show 10-r ≤ 10-y by linarith) hem
  have t2 := Real.rpow_le_rpow (show 0 ≤ 1-10*r by linarith)
    (show 1-10*r ≤ 1-10*y by linarith) hem
  have h3 := near_tangent (show 0 ≤ 1+y by linarith) (show 0 ≤ 1+x by linarith)
  have t3 := rpow_one_add_le_one_add_mul_self (show -1 ≤ y by linarith) hem (by norm_num)
  have bound : R*(1+y)^(1/255:ℝ)-D*(l^(1/255:ℝ)+(1/255:ℝ)*(y-l))-
      ((10-y)^(1/255:ℝ)+10*(1-10*y)^(1/255:ℝ)) ≤ b := by
    linarith only [t1,t2,hs,mul_le_mul_of_nonneg_left t3 hR,
      mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr (hlx.trans hxy))]
  unfold near_fun
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hR,
    mul_le_mul_of_nonneg_left (near_increment hl hlx hxy (hyr.trans hr)) (hR.trans hD),
    mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hxy)]

private theorem near_before {D R a x : ℝ} (hR : 0 ≤ R) (hD : R ≤ D)
    (hx : 0 ≤ x) (hxa : x ≤ a) (ha : a ≤ 0.1)
    (hs : 0 ≤ R-D*a^(1/255:ℝ)-
      ((10-(0:ℝ))^(1/255:ℝ)+10*(1-10*(0:ℝ))^(1/255:ℝ))) :
    near_fun D R x ≤ near_fun D R a := by
  have ha0 := hx.trans hxa
  have hem : (0:ℝ) ≤ 1/255 := by norm_num
  have h1 := near_tangent (show 0 ≤ 10-x by linarith) (show 0 ≤ 10-a by linarith)
  have h2 := near_tangent (show 0 ≤ 1-10*x by linarith) (show 0 ≤ 1-10*a by linarith)
  have t1 := Real.rpow_le_rpow (show 0 ≤ 10-x by linarith)
    (show 10-x ≤ 10-0 by linarith) hem
  have t2 := Real.rpow_le_rpow (show 0 ≤ 1-10*x by linarith)
    (show 1-10*x ≤ 1-10*0 by linarith) hem
  have h3 := near_tangent (show 0 ≤ 1+x by linarith) (show 0 ≤ 1+a by linarith)
  have t3 := Real.one_le_rpow (show 1 ≤ 1+x by linarith) hem
  have bound : 0 ≤ R*(1+x)^(1/255:ℝ)-D*a^(1/255:ℝ)-
      ((10-x)^(1/255:ℝ)+10*(1-10*x)^(1/255:ℝ)) := by
    linarith only [t1,t2,hs,mul_le_mul_of_nonneg_left t3 hR]
  unfold near_fun
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hR,
    mul_le_mul_of_nonneg_left (near_tangent ha0 hx) (hR.trans hD),
    mul_nonneg bound (sub_nonneg.mpr hxa)]

private theorem binary_near (z : ℝ) (h : 0 ≤ z) (k : z ≤ 0.1) :
    (10-z)^(256/255:ℝ) + |1-10*z|^(256/255:ℝ) -
      (9^(256/255:ℝ)+742.018)*(1+|z|^(256/255:ℝ)) +
      742.018*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
  let D := (9:ℝ)^(256/255:ℝ) + 742.018
  let R := (742.018:ℝ)*(1/2:ℝ)^(1/255:ℝ)
  have hR : 0 ≤ R := by unfold R; positivity
  have hD : R ≤ D := by
    have s := Real.rpow_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 1/255)
    unfold D R
    linarith only [s, Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 9) (256/255)]
  have hz : 0 < 1+z := by linarith
  have he : 742.018*(1+z)*(((1+z)/2)^(1/255:ℝ)) = R*(1+z)^(256/255:ℝ) := by
    rw [show (1+z)/2 = 1/2*(1+z) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hz.le,
      show (256/255:ℝ) = 1/255+1 by norm_num, Real.rpow_add_one hz.ne']
    unfold R
    ring
  rw [abs_of_nonneg h, abs_of_nonneg (show 0 ≤ 1-10*z by linarith), he]
  change near_fun D R z ≤ 0
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := binary_near_numeric
  have low : near_fun D R 0.000492 ≤ -0.000001 := h₅
  have tiny (x : ℝ) (hx : 0.000492 ≤ x) (hx' : x ≤ 0.000493) :
      near_fun D R x ≤ 0 := by
    have t := near_step hR hD (by norm_num : (0:ℝ) ≤ 0.000492) le_rfl hx hx'
      (by norm_num) h₁
    linarith only [t,low,hx']
  have small (x : ℝ) (hx : 0.000493 ≤ x) (hx' : x ≤ 0.002) :
      near_fun D R x ≤ 0 := by
    have t := near_step hR hD (by norm_num : (0:ℝ) ≤ 0.000493) le_rfl hx hx'
      (by norm_num) h₂
    exact t.trans (add_nonpos (tiny 0.000493 (by norm_num) le_rfl) (by simp))
  have middle (x : ℝ) (hx : 0.002 ≤ x) (hx' : x ≤ 0.08) :
      near_fun D R x ≤ 0 := by
    have t := near_step hR hD (by norm_num : (0:ℝ) ≤ 0.002) le_rfl hx hx'
      (by norm_num) h₃
    exact t.trans (add_nonpos (small 0.002 (by norm_num) le_rfl) (by simp))
  rcases le_total z 0.000492 with h₆|h₆
  · exact (near_before hR hD h h₆ (by norm_num) h₀).trans (low.trans (by norm_num))
  rcases le_total z 0.000493 with h₇|h₇
  · exact tiny z h₆ h₇
  rcases le_total z 0.002 with h₈|h₈
  · exact small z h₇ h₈
  rcases le_total z 0.08 with h₉|h₉
  · exact middle z h₈ h₉
  have t := near_step hR hD (by norm_num : (0:ℝ) ≤ 0.08) le_rfl h₉ k le_rfl h₄
  exact t.trans (add_nonpos (middle 0.08 (by norm_num) le_rfl) (by simp))

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem binary_far_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    y^(1/255:ℝ) ≤ x^(1/255:ℝ) + (1/255)*(x^(1/255:ℝ)/x)*(y-x) := by
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ y/x-1 by linarith only [div_nonneg hy hx.le])
    (show (0:ℝ) ≤ 1/255 by norm_num) (by norm_num)
  rw [add_sub_cancel,Real.div_rpow hy hx.le] at h
  have u := (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp h
  refine u.trans (le_of_eq ?_)
  rw [div_eq_mul_inv y x,div_eq_mul_inv (x^(1/255:ℝ)) x]
  have w : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  linear_combination (1/255)*x^(1/255:ℝ)*w

private theorem binary_far_q_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (256/255)*x^(1/255:ℝ)*(x-y) ≥ x^(256/255:ℝ)-y^(256/255:ℝ) := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/x-1 by linarith only [div_nonneg hy hx.le])
    (show (1:ℝ) ≤ 256/255 by norm_num)
  rw [add_sub_cancel,Real.div_rpow hy hx.le] at h
  have u := (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mp h
  have w : x^(256/255:ℝ) = x^(1/255:ℝ)*x := by
    rw [show (256/255:ℝ) = 1/255+1 by norm_num,Real.rpow_add hx,Real.rpow_one]
  rw [w] at u ⊢
  linarith only [u,congrArg (fun z => z*x^(1/255:ℝ)) (div_mul_cancel₀ y hx.ne')]

private theorem binary_far_lip {x y : ℝ}
    (hx : 0.1 ≤ x) (hx' : x ≤ 1) (hy : x ≤ y) :
    y^(1/255:ℝ)-x^(1/255:ℝ) ≤ (10/255)*(y-x) := by
  have hp : 0 < x := by linarith
  have bound : x^(1/255:ℝ)/x ≤ 10 := by
    rw [div_le_iff₀ hp]
    linarith only [hx,Real.rpow_le_one hp.le hx' (by norm_num : (0:ℝ) ≤ 1/255)]
  linarith only [binary_far_tangent hp (hp.le.trans hy),
      mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hy)]

private theorem binary_far_gap (z : ℝ) (h : 0.1 ≤ z) (k : z ≤ 1) :
    (1/1020)*(1-z)^2 ≤ 1+z^(256/255:ℝ) - (1+z)*(((1+z)/2)^(1/255:ℝ)) := by
  let f : ℝ → ℝ := fun x => x^(256/255:ℝ) - (1/510)*x^2
  have df (x : ℝ) : HasDerivAt f ((256/255)*x^(1/255:ℝ) - (1/255)*x) x := by
    have d := (Real.hasDerivAt_rpow_const (x:=x)
      (Or.inr (by norm_num : (1:ℝ) ≤ 256/255))).sub
      ((hasDerivAt_pow 2 x).const_mul (1/510:ℝ))
    rw [show (256/255:ℝ)-1 = 1/255 by norm_num] at d
    convert! d using 1
    norm_num
    ring
  have co : ContinuousOn f (Set.Icc (0.1:ℝ) 1) :=
    (show Continuous f from continuous_iff_continuousAt.mpr (fun x => (df x).continuousAt)).continuousOn
  have mo : StrictMonoOn (deriv f) (interior (Set.Icc (0.1:ℝ) 1)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(df x).deriv,(df y).deriv]
    have xp : 0 < x := by linarith only [hx.1]
    have yp : 0 < y := xp.trans hxy
    have bd : 1 ≤ y^(1/255:ℝ)/y := by
      rw [le_div_iff₀ yp,one_mul]
      exact Real.self_le_rpow_of_le_one yp.le hy.2.le (by norm_num)
    linarith only [binary_far_tangent yp xp.le,hxy,
      mul_le_mul_of_nonpos_right bd (sub_nonpos.mpr hxy.le)]
  have hc := (mo.strictConvexOn_of_deriv (convex_Icc _ _) co).convexOn
  have e := hc.2 (show (1:ℝ) ∈ Set.Icc (0.1:ℝ) 1 from ⟨by norm_num,le_rfl⟩)
    (show z ∈ Set.Icc (0.1:ℝ) 1 from ⟨h,k⟩)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,f,Real.one_rpow] at e
  have w : ((1+z)/2)^(256/255:ℝ) = ((1+z)/2)^(1/255:ℝ)*((1+z)/2) := by
    rw [show (256/255:ℝ) = 1/255+1 by norm_num,
      Real.rpow_add (by linarith : 0 < (1+z)/2),Real.rpow_one]
  rw [show (1:ℝ)/2*1+1/2*z = (1+z)/2 by ring,w] at e
  linarith only [e]

private theorem binary_far_upper {z u v : ℝ} (h : 0.1 ≤ z) (k : z ≤ 1)
    (hu : u = (10-z)/9) (hv : v = (10*z-1)/9) :
    u^(256/255:ℝ)+v^(256/255:ℝ)-(1+z^(256/255:ℝ)) ≤
    (2/255)*(1-z)^2 := by
  have up : 0 < u := by linarith only [hu,k]
  have vp : 0 ≤ v := by linarith only [hv,h]
  have zp : 0 < z := by linarith only [h]
  have vu : v ≤ u := by linarith only [hu,hv,k]
  have vz : v ≤ z := by linarith only [hv,k]
  have eq₁ : u-1 = (1-z)/9 := by linarith only [hu]
  have eq₂ : v-z = -((1-z)/9) := by linarith only [hv]
  have step : 0 ≤ (1-z)/9 := by linarith only [k]
  have first := binary_far_q_tangent up (by norm_num : (0:ℝ) ≤ 1)
  rw [eq₁,Real.one_rpow] at first
  rcases le_total z (1/2) with case1|case2
  · have second : v^(256/255:ℝ)-z^(256/255:ℝ) ≤ -(1-z)/9*z^(1/255:ℝ) := by
      have w (x : ℝ) (hp : 0 ≤ x) : x^(256/255:ℝ) = x^(1/255:ℝ)*x := by
        rw [show (256/255:ℝ) = 1/255+1 by norm_num,Real.rpow_add' hp (by norm_num),Real.rpow_one]
      rw [w v vp,w z zp.le]
      linarith only [mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow vp vz (by norm_num : (0:ℝ) ≤ 1/255)) vp,
        congrArg (fun x => x*z^(1/255:ℝ)) eq₂]
    have small : (256/255)*u^(1/255:ℝ)-z^(1/255:ℝ) ≤ (18/255)*(1-z) := by
      linarith only [binary_far_lip h k (show z ≤ u by linarith only [hu,k]),
        Real.rpow_le_one zp.le k (by norm_num : (0:ℝ) ≤ 1/255),case1,hu]
    linarith only [first,second,mul_le_mul_of_nonneg_right small step]
  · have heavy : 0.1 ≤ v := by linarith only [case2,hv]
    have second := binary_far_q_tangent (show 0 < v by linarith only [heavy]) zp.le
    rw [eq₂] at second
    have large : (256/255)*(u^(1/255:ℝ)-v^(1/255:ℝ)) ≤ (18/255)*(1-z) := by
      linarith only [binary_far_lip heavy (vz.trans k) vu,hu,hv,k]
    linarith only [first,second,mul_le_mul_of_nonneg_right large step]

private theorem binary_far (z : ℝ) (h : 0.1 ≤ z) (k : z ≤ 1) :
    (10-z)^(256/255:ℝ) + |1-10*z|^(256/255:ℝ) -
    (9^(256/255:ℝ)+742.018)*(1+|z|^(256/255:ℝ)) +
    742.018*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
  let u := (10-z)/9
  let v := (10*z-1)/9
  have hu : 0 ≤ u := by unfold u; linarith only [k]
  have hv : 0 ≤ v := by unfold v; linarith only [h]
  have p9 : 0 ≤ (9:ℝ)^(256/255:ℝ) := Real.rpow_nonneg (by norm_num) _
  have b9 : (9:ℝ)^(256/255:ℝ) ≤ 81 := by
    have b := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 9)
      (by norm_num : (256/255:ℝ) ≤ 2)
    rw [Real.rpow_two] at b
    linarith only [b]
  have ub := binary_far_upper h k (show u = (10-z)/9 from rfl) (show v = (10*z-1)/9 from rfl)
  rw [abs_of_nonneg (show 0 ≤ z by linarith only [h]),
    show |1-10*z| = 9*v by rw [abs_of_nonpos (by linarith only [h])]; unfold v; ring,
    show 10-z = 9*u by unfold u; ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9) hu,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9) hv]
  linarith only [mul_le_mul_of_nonneg_left ub p9,
    mul_le_mul_of_nonneg_right b9 (sq_nonneg (1-z)),binary_far_gap z h k,sq_nonneg (1-z)]

private theorem binary_negative (zero :
    (10:ℝ)^(256/255:ℝ)+1-(9^(256/255:ℝ)+742.018)+742.018*(1/2:ℝ)^(1/255:ℝ) ≤ 0)
    (z : ℝ) (h : -1 ≤ z) (k : z ≤ 0) :
    (10-z)^(256/255:ℝ) + |1-10*z|^(256/255:ℝ) -
      ((9:ℝ)^(256/255:ℝ)+742.018)*(1+|z|^(256/255:ℝ)) +
       742.018*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
  let q := (256/255:ℝ)
  have h1 : ∀ a b : ℝ, 0 ≤ a → b = (1+z)*a+(-z)*11 →
      b^q ≤ a^q+(-z)*121 := by
    intro a b p e
    have H : b^q ≤ (1+z)*a^q+(-z)*(11:ℝ)^q := by
      rw [e]
      exact (convexOn_rpow (show 1 ≤ q by norm_num [q])).2 (show a ∈ Set.Ici (0:ℝ) from p)
        (show (11:ℝ) ∈ Set.Ici (0:ℝ) by exact (by norm_num : (0:ℝ) ≤ 11))
        (by linarith) (by linarith) (by ring)
    have U : (11:ℝ)^q ≤ 121 := by
      have t := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 11)
        (show q ≤ (2:ℝ) by norm_num [q])
      rw [Real.rpow_two] at t
      norm_num at t
      exact t
    linarith only [H,mul_le_mul_of_nonneg_left U (neg_nonneg.mpr k),
      mul_nonpos_of_nonpos_of_nonneg k (Real.rpow_nonneg p q)]
  have A := h1 10 (10-z) (by norm_num) (by ring)
  have B := h1 1 (1-10*z) (by norm_num) (by ring)
  rw [Real.one_rpow] at B
  have L : (1/2:ℝ) ≤ (1/2:ℝ)^(1/255:ℝ) := by
    have t := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) (by norm_num : (1/255:ℝ) ≤ 1)
    rwa [Real.rpow_one] at t
  have C := Real.rpow_le_rpow (by linarith : (0:ℝ) ≤ (1+z)/2)
    (by linarith : (1+z)/2 ≤ (1/2:ℝ)) (by norm_num : (0:ℝ) ≤ 1/255)
  have E : 0 ≤ ((9:ℝ)^q+742.018)*|z|^q := by positivity
  rw [abs_of_nonneg (show 0 ≤ 1-10*z by linarith)]
  unfold q at A B E
  linarith only [A,B,E,zero,k,mul_le_mul_of_nonneg_left C (by linarith : 0 ≤ 1+z),
    mul_le_mul_of_nonpos_left L k]

private theorem binary_scale
    (base : ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
      (10-z)^(256/255:ℝ) + |1-10*z|^(256/255:ℝ) -
      ((9:ℝ)^(256/255:ℝ)+742.018)*(1+|z|^(256/255:ℝ)) +
       742.018*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0)
    (a b : ℝ) (large : |b| ≤ |a|) :
    |10*a-b|^(256/255:ℝ) + |10*b-a|^(256/255:ℝ) +
      (2*742.018)*|(a+b)/2|^(256/255:ℝ) ≤
      ((9:ℝ)^(256/255:ℝ)+742.018)*(|a|^(256/255:ℝ)+|b|^(256/255:ℝ)) := by
  by_cases ha : a=0
  · subst a
    have hb : b=0 := abs_nonpos_iff.mp (by simpa using large)
    subst b
    simp [Real.zero_rpow (by norm_num : (256/255:ℝ) ≠ 0)]
  let z := b/a
  have az : a*z=b := by unfold z; field_simp
  have range : |z| ≤ 1 := by
    rw [show z = b/a from rfl, abs_div]
    exact div_le_one_of_le₀ large (abs_nonneg _)
  obtain ⟨l,u⟩ := abs_le.mp range
  have e : 2*|(1+z)/2|^(256/255:ℝ) = (1+z)*(((1+z)/2)^(1/255:ℝ)) := by
    have p : 0 ≤ (1+z)/2 := by linarith
    rw [abs_of_nonneg p,show (256/255:ℝ) = 1/255+1 by norm_num,
      Real.rpow_add_of_nonneg p (by norm_num) (by norm_num), Real.rpow_one]
    ring
  have step : |10-z|^(256/255:ℝ)+|10*z-1|^(256/255:ℝ)+
      (2*742.018)*|(1+z)/2|^(256/255:ℝ) ≤
      ((9:ℝ)^(256/255:ℝ)+742.018)*(1+|z|^(256/255:ℝ)) := by
    rw [abs_of_nonneg (show 0 ≤ 10-z by linarith), abs_sub_comm (10*z)]
    linarith only [base z l u, e]
  rw [show 10*a-b=a*(10-z) by rw [mul_sub,az]; ring,
      show 10*b-a=a*(10*z-1) by linarith only [az],
      show (a+b)/2=a*((1+z)/2) by linarith only [az],
      show |b|^(256/255:ℝ)=|a*z|^(256/255:ℝ) by rw [az]]
  simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left step (Real.rpow_nonneg (abs_nonneg a) (256/255:ℝ))]

private theorem binary_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E →L[ℝ] ℝ) (hf : ‖F‖=1) (hg : ‖G‖=1)
    (μ : Measure (ℝ × ℝ))
    (rep : ∀ a b : ℝ, Integrable (fun t : ℝ × ℝ => |a*t.1 + b*t.2|^(256/255:ℝ)) μ ∧
      ‖a • F + b • G‖^(256/255:ℝ) = ∫ t : ℝ × ℝ, |a*t.1 + b*t.2|^(256/255:ℝ) ∂μ)
    (scalar : ∀ a b : ℝ,
    |10*a-b|^(256/255:ℝ) + |10*b-a|^(256/255:ℝ) +
      (2*742.018)*|(a+b)/2|^(256/255:ℝ) ≤
      ((9:ℝ)^(256/255:ℝ)+742.018)*(|a|^(256/255:ℝ)+|b|^(256/255:ℝ))) :
    ‖(10:ℝ) • F-G‖^(256/255:ℝ)+‖(10:ℝ) • G-F‖^(256/255:ℝ)+
      (2*742.018)*(‖F+G‖/2)^(256/255:ℝ) ≤ ((9:ℝ)^(256/255:ℝ)+742.018)*(1+1) := by
  let V (a b : ℝ) := fun t : ℝ × ℝ => |a*t.1 + b*t.2|^(256/255:ℝ)
  have I (a b) : Integrable (V a b) μ := (rep a b).1
  have mono : ∀ t, V 10 (-1) t + V (-1) 10 t + (2*742.018)*V (1/2) (1/2) t ≤
       ((9:ℝ)^(256/255:ℝ)+742.018)*(V 1 0 t+V 0 1 t) := by
    intro t
    simp only [V,neg_one_mul,one_mul,zero_mul,add_zero,zero_add]
    rw [show -t.1 + 10*t.2 = 10*t.2-t.1 by ring,
        show 1/2*t.1+1/2*t.2=(t.1+t.2)/2 by ring, ← sub_eq_add_neg]
    exact scalar _ _
  have e := integral_mono
    (((I 10 (-1)).add (I (-1) 10)).add ((I (1/2) (1/2)).const_mul (2*742.018)))
    (((I 1 0).add (I 0 1)).const_mul ((9:ℝ)^(256/255:ℝ)+742.018)) mono
  have eq (a b) : (∫ t, V a b t ∂μ) = ‖a • F+b • G‖^(256/255:ℝ) := (rep a b).2.symm
  simp only [Pi.add_apply] at e
  have I₁ : Integrable (fun t => V 10 (-1) t+V (-1) 10 t) μ :=
    (I 10 (-1)).add (I (-1) 10)
  rw [integral_add I₁
      ((I (1/2) (1/2)).const_mul (2*742.018)),integral_add (I 10 (-1)) (I (-1) 10),
      integral_const_mul,integral_const_mul,integral_add (I 1 0) (I 0 1)] at e
  have hmid : ‖(1/2:ℝ) • F+(1/2:ℝ) • G‖ = ‖F+G‖/2 := by
    rw [← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    ring
  simp only [eq, hmid, one_smul,zero_smul,add_zero,zero_add,hf,hg,Real.one_rpow] at e
  rw [show ((10:ℝ) • F+(-1:ℝ) • G)=(10:ℝ) • F-G by module,
    show ((-1:ℝ) • F+(10:ℝ) • G)=(10:ℝ) • G-F by module] at e
  exact e

private theorem binary_convert (A B T : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 ≤ T)
    (hu : T ≤ 2) (root : (742.018:ℝ) ≤ (735.652:ℝ)*(9:ℝ)^(1/255:ℝ))
    (e : A^(256/255:ℝ)+B^(256/255:ℝ)+(2*742.018)*(T/2)^(256/255:ℝ)
      ≤ ((9:ℝ)^(256/255:ℝ)+742.018)*(1+1)) :
    (9/(256/255:ℝ))*((B/9)^(256/255:ℝ)-1) +
    (9/(256/255:ℝ))*((A/9)^(256/255:ℝ)-1) ≤ 735.652*(2-T) := by
  let q := (256/255:ℝ)
  have conj : Real.HolderConjugate 256 q :=
    Real.holderConjugate_iff.mpr (by norm_num [q])
  have y := Real.young_inequality_of_nonneg (by norm_num : (0:ℝ) ≤ 1)
    (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) conj
  rw [one_mul, Real.one_rpow] at y
  unfold q at y
  have num : (9:ℝ)^(256/255:ℝ) = (9:ℝ)^(1/255:ℝ)*9 := by
    rw [show (256/255:ℝ)=1/255+1 by norm_num,Real.rpow_add_one (by norm_num)]
  have ex : A^(256/255:ℝ)+B^(256/255:ℝ)-2*(9:ℝ)^(256/255:ℝ) ≤
      (256/255:ℝ)*735.652*9^(1/255:ℝ)*(2-T) := by
    linarith only [e, y, mul_le_mul_of_nonneg_right root (sub_nonneg.mpr hu)]
  have hn : 0 < (9:ℝ)^(256/255:ℝ) := by positivity
  rw [Real.div_rpow hb (by norm_num), Real.div_rpow ha (by norm_num)]
  field_simp
  rw [num] at ex ⊢
  linarith only [ex]

private theorem all_scalars (a b : ℝ) :
    |10*a-b|^(256/255:ℝ) + |10*b-a|^(256/255:ℝ) +
      (2*742.018)*|(a+b)/2|^(256/255:ℝ) ≤
      ((9:ℝ)^(256/255:ℝ)+742.018)*(|a|^(256/255:ℝ)+|b|^(256/255:ℝ)) := by
  have base (z : ℝ) (l : -1 ≤ z) (u : z ≤ 1) :
      (10-z)^(256/255:ℝ) + |1-10*z|^(256/255:ℝ) -
      ((9:ℝ)^(256/255:ℝ)+742.018)*(1+|z|^(256/255:ℝ)) +
       742.018*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
    rcases le_total z 0 with h|h
    · apply binary_negative _ z l h
      have hh := binary_near 0 le_rfl (by norm_num)
      simpa only [sub_zero, mul_zero, abs_one, Real.one_rpow, abs_zero,
        Real.zero_rpow (by norm_num : (256/255:ℝ) ≠ 0), add_zero, mul_one] using hh
    rcases le_total z 0.1 with k|k
    · exact binary_near z h k
    · exact binary_far z k u
  rcases le_total |b| |a| with k|k
  · exact binary_scale base a b k
  · rw [add_comm (|10*a-b|^(256/255:ℝ)), add_comm a b, add_comm (|a|^(256/255:ℝ))]
    exact binary_scale base b a k

private theorem dual_from_moments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E →L[ℝ] ℝ) (hf : ‖F‖=1) (hg : ‖G‖=1)
    (rep : ∃ μ : Measure (ℝ × ℝ), ∀ a b : ℝ,
      Integrable (fun t : ℝ × ℝ => |a*t.1 + b*t.2|^(256/255:ℝ)) μ ∧
      ‖a • F + b • G‖^(256/255:ℝ) = ∫ t : ℝ × ℝ, |a*t.1 + b*t.2|^(256/255:ℝ) ∂μ) :
    (9/(256/255:ℝ))*((‖(10:ℝ) • G-F‖/9)^(256/255:ℝ)-1) +
    (9/(256/255:ℝ))*((‖(10:ℝ) • F-G‖/9)^(256/255:ℝ)-1) ≤
       735.652*(2-‖F+G‖) := by
  obtain ⟨μ,hμ⟩ := rep
  exact binary_convert _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (by linarith only [norm_add_le F G,hf,hg]) bias_root_nine
    (binary_integral F G hf hg μ hμ all_scalars)

theorem solution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (T : E →ₗ[ℝ] (H →ₗ[ℝ] H)) (symm : ∀ X, (T X).IsSymmetric)
    (iso : ∀ X, schattenPNorm 256 (T X) = ‖X‖)
    (two : ∀ F G : E →L[ℝ] ℝ, ‖F‖=1 → ‖G‖=1 →
      ∃ μ : Measure (ℝ × ℝ), ∀ a b : ℝ,
       Integrable (fun t : ℝ × ℝ => |a*t.1 + b*t.2|^(256/255:ℝ)) μ ∧
       ‖a • F + b • G‖^(256/255:ℝ) = ∫ t : ℝ × ℝ, |a*t.1 + b*t.2|^(256/255:ℝ) ∂μ)
    (A B C : E) :
    ‖A‖+‖B‖+‖C‖-‖A+B+C‖ ≤
      123.91*((‖A‖+‖B‖-‖A+B‖)+(‖A‖+‖C‖-‖A+C‖)+(‖B‖+‖C‖-‖B+C‖)) := by
  refine hlawka_12391_from_two_binary_estimates E ?_ ?_ A B C
  · intro X Y hx hy
    have b := primal_256 H (T X) (T Y) (symm X) (symm Y)
    simp only [← T.map_smul, ← T.map_sub, ← T.map_add, iso, hx, hy, Real.one_rpow] at b
    rw [one_add_one_eq_two] at b
    exact b
  · intro F G hf hg
    exact dual_from_moments F G hf hg (two F G hf hg)
