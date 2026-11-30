-- Prove2me | solution 1 for GRH.centered_moebius_vinogradov_korobov_saving_below_three_fifths
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T12:30:07.296365+00:00
-- url     : https://prove2.me/submissions/2249abb5-2ecb-402c-ad68-ba1a01099615

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments
import Theorems.hex_a2.hex_4f.Thm_GRH_perron_cancellation_from_sublogarithmic_zero_free_strips
import Theorems.hex_69.hex_2c.Thm_GRH_fixed_character_reciprocal_bound_in_vinogradov_korobov_log_power_strips
import Theorems.hex_4b.hex_a5.Thm_GRH_uniform_moebius_progressions_at_every_logarithmic_order
import Theorems.hex_59.hex_5f.Thm_GRH_centered_moebius_uniform_large_modulus_range
import Theorems.hex_f4.hex_d6.Thm_GRH_all_logarithmic_orders_for_centered_bilinear_and_rational_sums
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius GRH.LogMoments GRH.AdditiveMoebiusSpectrum
open scoped Classical

private abbrev Exponent := {a : ℝ // 1/2 < a ∧ a < 3/5}

private noncomputable def vkRadius (E : Exponent) (n : ℕ) := (scale n)^E.val

private noncomputable def W (E : Exponent) (c : ℝ) (n : ℕ) := Real.exp (c*vkRadius E n)
private noncomputable def twisted {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :=
  ∑ n ∈ Icc 1 N, χ n*(ArithmeticFunction.moebius n : ℂ)

private theorem scaleOne (n : ℕ) : 1 ≤ scale n := by
  unfold scale
  linarith [Real.log_nonneg (by simp : (1:ℝ) ≤ (n:ℝ)+1)]

private theorem radiusOne (E : Exponent) (n : ℕ) : 1 ≤ vkRadius E n := by
  exact Real.one_le_rpow (scaleOne n) (by linarith only [E.property.1])

private theorem rpos (E : Exponent) (n : ℕ) : 0 < vkRadius E n := lt_of_lt_of_le zero_lt_one (radiusOne E n)

private theorem radiusSquare (E : Exponent) (n : ℕ) : scale n ≤ vkRadius E n^2 := by
  unfold vkRadius;rw [←Real.rpow_natCast,←Real.rpow_mul (le_trans zero_le_one (scaleOne n))]
  calc scale n = (scale n)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (scaleOne n) (by push_cast;linarith only [E.property.1])

private theorem radiusCmp (E : Exponent) {n m : ℕ} (h : (n:ℝ)+1 ≤ 2*((m:ℝ)+1)^2) :
    vkRadius E n ≤ 2*vkRadius E m := by
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at l
  have sc : scale n ≤ 2 * scale m := by
    unfold scale
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ea : 0 ≤ E.val := by linarith only [E.property.1]
  have eb : E.val ≤ 1 := by linarith only [E.property.2]
  calc vkRadius E n ≤ (2*scale m)^E.val := Real.rpow_le_rpow (le_trans zero_le_one (scaleOne n)) sc ea
    _ = (2:ℝ)^E.val*vkRadius E m := Real.mul_rpow (by norm_num) (le_trans zero_le_one (scaleOne m))
    _ ≤ 2*vkRadius E m := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) eb).trans_eq (Real.rpow_one _)) (rpos E m).le

private theorem radiusMono (E : Exponent) {m n : ℕ} (h : m ≤ n) : vkRadius E m ≤ vkRadius E n := by
  apply Real.rpow_le_rpow (le_trans zero_le_one (scaleOne m)) _ (show 0 ≤ E.val by linarith only [E.property.1])
  exact add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) 1

private theorem wp (E : Exponent) (c : ℝ) (n : ℕ) : 0 < W E c n := Real.exp_pos _
private theorem rateMono (E : Exponent) {c d : ℝ} (h : c≤d) (n : ℕ) : W E c n ≤ W E d n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (rpos E n).le)
private theorem indexMono (E : Exponent) {n m : ℕ} {c : ℝ} (hc : 0≤c) (hn : n≤ m) : W E c n ≤ W E c m :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (radiusMono E hn) hc)
private theorem addRate (E : Exponent) (c d : ℝ) (n : ℕ) : W E (c+d) n = W E c n * W E d n := by
  simp only [W,add_mul,Real.exp_add]
private theorem squareRootIndex (E : Exponent) (N : ℕ) : vkRadius E N ≤ 2*vkRadius E N.sqrt := by
  apply radiusCmp E
  have h : N+1 ≤ (N.sqrt+1)^2 := by simpa only [pow_two,Nat.succ_eq_add_one] using Nat.succ_le_of_lt (Nat.lt_succ_sqrt N)
  have hh : (N:ℝ)+1 ≤ ((N.sqrt:ℝ)+1)^2 := by exact_mod_cast h
  nlinarith only [hh,sq_nonneg ((N.sqrt:ℝ)+1)]

private theorem allTwists (E : Exponent) (q : ℕ) [NeZero q] :
    ∃ c : ℝ, 0<c ∧ ∃ K : ℝ, 0≤K ∧ ∀ (χ : DirichletCharacter ℂ q) (N : ℕ),
      W E c N * ‖twisted χ N‖ ≤ K*((N:ℝ)+1) := by
  classical
  have one (χ : DirichletCharacter ℂ q) : ∃ c : ℝ, 0<c ∧ ∃ K : ℝ, 0≤K ∧
      ∀ N : ℕ, W E c N * ‖twisted χ N‖ ≤ K*((N:ℝ)+1) := by
    let g := 1/E.val-1
    have ep : 0 < E.val := by linarith only [E.property.1]
    have gg : 2/3 < g := by
      have hh : 5/3 < 1/E.val := (lt_div_iff₀ ep).2 (by linarith only [E.property.2])
      dsimp [g];linarith
    have gg1 : g ≤ 1 := by
      have hh : 1/E.val ≤ 2 := (div_le_iff₀ ep).2 (by linarith only [E.property.1])
      dsimp [g];linarith
    obtain ⟨G,he,d,hd,hd8,C,hC,hreg⟩ := GRH.fixed_character_reciprocal_bound_in_vinogradov_korobov_log_power_strips q χ g gg
    have hcoef (n : ℕ) : ‖χ n*(ArithmeticFunction.moebius n:ℂ)‖ ≤ 1 := by
      have hm : ‖(ArithmeticFunction.moebius n:ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast];exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
      rw [norm_mul];simpa using mul_le_mul (χ.norm_le_one _) hm (norm_nonneg _) zero_le_one
    have H := GRH.perron_cancellation_from_sublogarithmic_zero_free_strips _ G g (by linarith : 0 ≤ g) gg1 hcoef he d C hd hd8 hC hreg
    have ex : 1/(1+g)=E.val := by dsimp [g];field_simp;ring
    rw [ex] at H;exact H
  choose c hc K hK hb using one
  obtain ⟨χ₀,_,hlo⟩ := univ.exists_min_image c univ_nonempty
  obtain ⟨χ₁,_,hhi⟩ := univ.exists_max_image K univ_nonempty
  refine ⟨c χ₀,hc _,K χ₁,hK _,fun χ N => ?_⟩
  exact (mul_le_mul_of_nonneg_right (rateMono E (hlo χ (mem_univ _)) N) (norm_nonneg _)).trans
    ((hb χ N).trans (mul_le_mul_of_nonneg_right (hhi χ (mem_univ _)) (by positivity)))

private theorem ordinaryResidue (E : Exponent) (q : ℕ) [NeZero q] {c K : ℝ}
    (_hK : 0≤K) (ht : ∀ (χ : DirichletCharacter ℂ q) (N : ℕ), W E c N * ‖twisted χ N‖ ≤ K*((N:ℝ)+1))
    (a : ZMod q) (ha : IsUnit a) (N : ℕ) :
    W E c N*|residue a N| ≤ (Fintype.card (DirichletCharacter ℂ q):ℝ)*K*((N:ℝ)+1) := by
  classical
  have eq : (q.totient:ℂ)*(residue a N:ℂ) =
      ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * twisted χ N := by
    unfold residue twisted
    push_cast
    simp_rw [Finset.mul_sum]
    rw [sum_comm,show Ioc 0 N=Icc 1 N by ext k;simp;omega]
    apply sum_congr rfl
    intro n _
    rw [show (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (χ n * (ArithmeticFunction.moebius n:ℂ))) =
       (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ n) * (ArithmeticFunction.moebius n:ℂ) by
          rw [Finset.sum_mul];apply sum_congr rfl;intros;ring,
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (n:ZMod q)]
    by_cases h : (n:ZMod q)=a <;> simp [h,Ne.symm]
  have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hnorm : |residue a N| ≤ ‖∑ χ : DirichletCharacter ℂ q, χ a⁻¹*twisted χ N‖ := by
    rw [← eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
    exact le_mul_of_one_le_left (abs_nonneg _) hφ
  calc _ ≤ W E c N * ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ * twisted χ N‖ :=
            mul_le_mul_of_nonneg_left (hnorm.trans (norm_sum_le _ _)) (wp E _ _).le
    _ = ∑ χ : DirichletCharacter ℂ q, W E c N * ‖χ a⁻¹ * twisted χ N‖ := Finset.mul_sum ..
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, K*((N:ℝ)+1) := by
      apply sum_le_sum;intro χ _
      apply le_trans _ (ht χ N)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) (wp E _ _).le
    _ = _ := by simp [mul_assoc]

private noncomputable def coeff (q n : ℕ) [NeZero q] : ℝ :=
  if IsUnit (n:ZMod q) then (ArithmeticFunction.moebius n:ℝ) else 0
private noncomputable def principalPrefix (q N : ℕ) [NeZero q] := ∑ n ∈ Ioc 0 N, coeff q n

private theorem principalCharacterSum (q N : ℕ) [NeZero q] : (principalPrefix q N:ℂ) = twisted (1:DirichletCharacter ℂ q) N := by
  unfold principalPrefix twisted
  rw [show Ioc 0 N=Icc 1 N by ext k;simp;omega]
  push_cast;apply sum_congr rfl;intro n _
  by_cases h : IsUnit (n:ZMod q)
  · simp [coeff,h,MulChar.one_apply h]
  · simp [coeff,h,MulChar.map_nonunit _ h]

private theorem harmStep (q n : ℕ) [NeZero q] :
    GRH.reducedMoebiusHarmonic q (n+1) =
      GRH.reducedMoebiusHarmonic q n + coeff q (n+1) / ((n:ℝ)+1) := by
  unfold GRH.reducedMoebiusHarmonic
  rw [sum_Ioc_succ_top (Nat.zero_le n)]
  unfold coeff
  split_ifs <;> simp_all

private noncomputable def boundary (q n : ℕ) [NeZero q] :=
  GRH.reducedMoebiusHarmonic q n - principalPrefix q n/((n:ℝ)+1)

private theorem boundaryStep (q n : ℕ) [NeZero q] :
    boundary q (n+1) - boundary q n =
      principalPrefix q (n+1)/(((n:ℝ)+1)*((n:ℝ)+2)) := by
  have hp : principalPrefix q (n+1)=principalPrefix q n+coeff q (n+1) := Finset.sum_Ioc_succ_top (Nat.zero_le n) _
  unfold boundary
  rw [harmStep,hp];push_cast
  field_simp; ring

-- A positive telescoping majorant for the reciprocal tails after Abel summation.
private theorem invScaleStep (n : ℕ) :
    1/(((n:ℝ)+1)*(scale (n+1))^2) ≤ 2*(1/scale n - 1/scale (n+1)) := by
  let x := (n:ℝ)+1
  have hx : 1≤x := by dsimp [x];simp
  have hx0 : 0<x := by linarith
  have hxp : 0<x+1 := by positivity
  have hh := Real.one_sub_inv_le_log_of_pos (div_pos hxp hx0)
  rw [Real.log_div hxp.ne' hx0.ne',inv_div] at hh
  have hlog : 1/(x+1) ≤ scale (n+1)-scale n := by
    have he : 1-x/(x+1)=1/(x+1) := by field_simp;ring
    rw [he] at hh
    simpa only [scale,Nat.cast_add,Nat.cast_one,add_sub_add_left_eq_sub,x] using hh
  have hnext : 0<scale (n+1) := by linarith only [scaleOne (n+1)]
  have hnow : 0<scale n := by linarith only [scaleOne n]
  have hs : scale n ≤ scale (n+1) := by linarith only [hlog,one_div_pos.mpr hxp]
  have h2 : 1/x ≤ 2*(scale (n+1)-scale n) := by
    have hxx : 1/x ≤ 2/(x+1) := by rw [div_le_div_iff₀ hx0 hxp];linarith
    linarith only [hxx,hlog,show 2/(x+1)=2*(1/(x+1)) by ring]
  change 1/(x*(scale (n+1))^2) ≤ _
  calc _ = (1/x)/((scale (n+1))^2) := by ring
    _ ≤ (2*(scale (n+1)-scale n))/((scale (n+1))^2) := div_le_div_of_nonneg_right h2 (sq_nonneg _)
    _ ≤ (2*(scale (n+1)-scale n))/(scale n*scale (n+1)) := by
          apply div_le_div_of_nonneg_left (by linarith) (mul_pos hnow hnext)
          simpa [sq] using mul_le_mul_of_nonneg_right hs hnext.le
    _ = _ := by field_simp

set_option maxHeartbeats 1100000 in
private theorem reciprocalTail (E : Exponent) (q : ℕ) [NeZero q] {c K : ℝ} (hc : 0<c) (hK : 0≤K)
    (hpre : ∀ n : ℕ, W E c n*|principalPrefix q n| ≤ K*((n:ℝ)+1)) :
    ∃ H : ℝ, 0≤H ∧ ∀ U : ℕ, W E (c/2) U*|GRH.reducedMoebiusHarmonic q U| ≤ H := by
  let d := c/2
  have hd : 0<d := by dsimp [d];positivity
  have hdc : d≤c := by dsimp [d];linarith
  let A := 24/d^4
  have hA : 0≤A := by dsimp [A];positivity
  have hpoly (j : ℕ) : (scale j)^2 ≤ A*W E d j := by
    have he := Real.pow_div_factorial_le_exp (d*vkRadius E j) (mul_nonneg hd.le (rpos E _).le) 4
    norm_num [Nat.factorial] at he
    dsimp [A,W];rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hd _)]
    have hp : (scale j)^2 ≤ vkRadius E j^4 := by
      calc _ ≤ (vkRadius E j^2)^2 := pow_le_pow_left₀ (le_trans zero_le_one (scaleOne j)) (radiusSquare E j) _
        _ = _ := by ring
    rw [mul_pow] at he
    nlinarith only [he,mul_le_mul_of_nonneg_left hp (pow_nonneg hd.le 4)]
  obtain ⟨H₀,hH₀,hqual⟩ := GRH.uniform_moebius_progressions_at_every_logarithmic_order.2.2 2
  let J := 2*(K*A)
  have hJ : 0≤J := by dsimp [J];positivity
  refine ⟨1+K+J+K,by positivity,fun U => ?_⟩
  have hstep (n : ℕ) (hn : U≤n) :
      W E d U*|boundary q (n+1)-boundary q n| ≤ J*(1/scale n-1/scale (n+1)) := by
    let j := n+1
    have hmono := indexMono E hd.le (show U≤j by dsimp [j];omega)
    have hweight : W E d U*(scale j)^2 ≤ A*W E c j := by
      calc _ ≤ W E d j*(A*W E d j) := mul_le_mul hmono (hpoly _) (sq_nonneg _) (wp E _ _).le
        _ = A*(W E d j*W E d j) := by ring
        _ = _ := by rw [←addRate E,show d+d=c by dsimp [d];ring]
    have hstrong : (W E d U*|principalPrefix q j|)*(scale j)^2 ≤ K*((j:ℝ)+1)*A := by
      calc _ = |principalPrefix q j| *(W E d U*(scale j)^2) := by ring
        _ ≤ |principalPrefix q j| *(A*W E c j) := mul_le_mul_of_nonneg_left hweight (abs_nonneg _)
        _ = (W E c j*|principalPrefix q j|)*A := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hpre j) hA
    have hp : 0<scale j := by linarith only [scaleOne j]
    have hsj : W E d U*|principalPrefix q j| ≤ K*((j:ℝ)+1)*A/(scale j)^2 := (le_div_iff₀ (sq_pos_of_pos hp)).2 hstrong
    have hden : 0<((n:ℝ)+1)*((n:ℝ)+2) := by positivity
    rw [boundaryStep,abs_div,abs_of_pos hden,mul_div_assoc']
    calc _ ≤ (K*((j:ℝ)+1)*A/(scale j)^2)/(((n:ℝ)+1)*((n:ℝ)+2)) := div_le_div_of_nonneg_right hsj hden.le
      _ = (K*A)*(1/(((n:ℝ)+1)*(scale (n+1))^2)) := by
        have hj : (j:ℝ)+1=(n:ℝ)+2 := by dsimp [j];push_cast;ring
        rw [hj];change _ / (scale (n+1))^2 / _ = _
        field_simp
      _ ≤ (K*A)*(2*(1/scale n-1/scale (n+1))) := mul_le_mul_of_nonneg_left (invScaleStep n) (mul_nonneg hK hA)
      _ = _ := by dsimp [J];ring
  have variation (Y : ℕ) (hy : U≤Y) : W E d U*|boundary q Y-boundary q U| ≤ J*(1/scale U-1/scale Y) := by
    induction Y,hy using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hab : |boundary q (n+1)-boundary q U| ≤ |boundary q (n+1)-boundary q n| + |boundary q n-boundary q U| := by
        simpa using abs_sub_le (boundary q (n+1)) (boundary q n) (boundary q U)
      calc _ ≤ W E d U*(|boundary q (n+1)-boundary q n|+|boundary q n-boundary q U|) :=
                mul_le_mul_of_nonneg_left hab (wp E _ _).le
        _ ≤ _ := by rw [mul_add];linarith only [hstep n hn,ih,show J*(1/scale n-1/scale (n+1))+J*(1/scale U-1/scale n)=J*(1/scale U-1/scale (n+1)) by ring]
  have endpoint (Y : ℕ) (hy : U≤Y) : W E d U*|principalPrefix q Y/((Y:ℝ)+1)| ≤ K := by
    rw [abs_div,abs_of_pos (by positivity : 0<(Y:ℝ)+1),mul_div_assoc',div_le_iff₀ (by positivity : 0<(Y:ℝ)+1)]
    exact (mul_le_mul_of_nonneg_right ((indexMono E hd.le hy).trans (rateMono E hdc Y)) (abs_nonneg _)).trans (hpre Y)
  obtain ⟨m,hm⟩ := exists_nat_ge (Real.exp (W E d U*H₀*Real.sqrt q))
  let Y := max U m
  have hy : U≤Y := le_max_left _ _
  have hm' : (m:ℝ)≤Y := by exact_mod_cast (le_max_right U m)
  have hlog : W E d U*H₀*Real.sqrt q ≤ scale Y := by
    have he : Real.exp (W E d U*H₀*Real.sqrt q) ≤ (Y:ℝ)+1 := by linarith only [hm,hm']
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hl;unfold scale;linarith only [hl]
  have hab : W E d U*|GRH.reducedMoebiusHarmonic q Y| ≤ 1 := by
    have h := hqual q Y;rw [show GRH.LogMoments.radius Y^2=scale Y from Real.sq_sqrt (le_trans zero_le_one (scaleOne Y))] at h
    have h' := mul_le_mul_of_nonneg_left h (wp E d U).le
    have hpY : 0<scale Y := by linarith only [scaleOne Y]
    by_contra! bad
    have contra := mul_lt_mul_of_pos_right bad hpY
    linarith only [h',hlog,contra,mul_assoc (W E d U) |GRH.reducedMoebiusHarmonic q Y| (scale Y),
      mul_assoc (W E d U) H₀ (Real.sqrt q),one_mul (scale Y)]
  have hvar : W E d U*|boundary q Y-boundary q U| ≤ J := by
    apply (variation Y hy).trans
    have hh : 1/scale U≤1 := (div_le_one (by linarith only [scaleOne U])).2 (scaleOne U)
    have hj : 0≤1/scale Y := one_div_nonneg.mpr (by linarith only [scaleOne Y])
    simpa using mul_le_mul_of_nonneg_left (show 1/scale U-1/scale Y≤1 by linarith only [hh,hj]) hJ
  have htri : |GRH.reducedMoebiusHarmonic q U| ≤
      |GRH.reducedMoebiusHarmonic q Y|+|principalPrefix q Y/((Y:ℝ)+1)|+
        |boundary q Y-boundary q U|+|principalPrefix q U/((U:ℝ)+1)| := by
    calc _ = |(GRH.reducedMoebiusHarmonic q Y-principalPrefix q Y/((Y:ℝ)+1) -
               (boundary q Y-boundary q U)) + principalPrefix q U/((U:ℝ)+1)| := by congr 1;unfold boundary;ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add_left ((abs_sub ..).trans (add_le_add_left (abs_sub ..) _)) _)
  change W E d U*_≤_
  apply (mul_le_mul_of_nonneg_left htri (wp E _ _).le).trans
  simp only [mul_add]
  linarith only [hab,endpoint Y hy,hvar,endpoint U le_rfl]

-- The exact gcd decomposition and signed-principalPrefix identities were proved in the earlier
-- cube-root logarithmic estimate. Their finite arithmetic is independent of the weight.

private theorem logDiv (n d : ℕ) (hd : 0<d) : scale n ≤ scale (n/d)+Real.log (d:ℝ) := by
  have hh := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/d))
  have e : (n:ℝ)+1 ≤ (((n/d : ℕ):ℝ)+1)*(d:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hh
  have hl := Real.log_le_log (by positivity) e
  rw [Real.log_mul (by positivity) (by exact_mod_cast hd.ne')] at hl
  unfold scale
  linarith

private theorem sumMultiples {R : Type*} [AddCommMonoid R] (p N : ℕ) (hp : 0 < p) (f : ℕ → R) :
    (∑ k ∈ (range (N+1)).filter (fun k => p ∣ k), f k) =
      ∑ k ∈ range (N/p+1), f (p*k) := by
  refine sum_nbij' (i:=fun k => k/p) (j:=fun k => p*k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1))))
  · intro k hk
    have h := (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp (mem_range.mp hk))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by simpa only [mul_comm] using h)),
      dvd_mul_right ..⟩
  · intro k hk
    exact Nat.mul_div_cancel' (mem_filter.mp hk).2
  · intro k _
    exact Nat.mul_div_cancel_left k hp
  · intro k hk
    rw [Nat.mul_div_cancel' (mem_filter.mp hk).2]

private theorem asRange {q : ℕ} (a : ZMod q) (N : ℕ) : residue a N =
    ∑ n ∈ range (N+1), if (n:ZMod q)=a then (ArithmeticFunction.moebius n:ℝ) else 0 := by
  unfold residue
  rw [show range (N+1)=insert 0 (Ioc 0 N) by ext n;simp,sum_insert (by simp)]
  simp

private def classSet {q : ℕ} [NeZero q] (a : ZMod q) (g : ℕ) : Finset (ZMod q) :=
  univ.filter (fun b => IsUnit b ∧ (g:ZMod q)*b=a)


private theorem decompose {q : ℕ} [NeZero q] (a : ZMod q) (N : ℕ) :
    let g := a.val.gcd q
    residue a N=(ArithmeticFunction.moebius g:ℝ)*∑ b ∈ classSet a g, residue b (N/g) := by
  classical
  let g := a.val.gcd q
  let F := fun n : ℕ => if (n:ZMod q)=a then (ArithmeticFunction.moebius n:ℝ) else 0
  have gg : g ∣ q := Nat.gcd_dvd_right .. 
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have gval {n : ℕ} (e : (n:ZMod q)=a) : n.gcd q=g := by
    have val : n%q=a.val := by simpa only [ZMod.val_natCast] using congrArg ZMod.val e
    exact (Nat.gcd_comm n q).trans ((Nat.gcd_rec q n).trans (by rw [val]))
  have restr : ∑ n ∈ range (N+1), F n = ∑ k ∈ range (N/g+1), F (g*k) := by
    rw [← sumMultiples g N gp F,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : g ∣ n
    · rw [if_pos h]
    · have no : (n:ZMod q)≠a := fun e => h (gval e ▸ Nat.gcd_dvd_left n q)
      simp [F,h,no]
  have row (k : ℕ) : F (g*k) = (ArithmeticFunction.moebius g:ℝ)*
      (if (k:ZMod q) ∈ classSet a g then (ArithmeticFunction.moebius k:ℝ) else 0) := by
    dsimp only [F]
    by_cases h : ((g*k:ℕ):ZMod q)=a
    · rw [if_pos h]
      have hprod : (g:ZMod q)*(k:ZMod q)=a := by simpa only [Nat.cast_mul] using h
      by_cases unit : IsUnit (k:ZMod q)
      · have mem : (k:ZMod q) ∈ classSet a g := mem_filter.mpr ⟨mem_univ _,unit,hprod⟩
        have cop := ((ZMod.isUnit_iff_coprime k q).mp unit).coprime_dvd_right gg
        rw [if_pos mem,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime cop.symm,Int.cast_mul]
      · have no : (k:ZMod q) ∉ classSet a g := fun mem => unit (mem_filter.mp mem).2.1
        have ns : ¬Squarefree (g*k) := by
          intro hs
          have hk := Nat.coprime_div_gcd_of_squarefree hs (NeZero.ne q)
          rw [gval h,Nat.mul_div_cancel_left k gp] at hk
          exact unit ((ZMod.isUnit_iff_coprime k q).mpr hk)
        rw [if_neg no,ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns,Int.cast_zero,mul_zero]
    · have no : (k:ZMod q) ∉ classSet a g := fun mem => h (by simpa only [Nat.cast_mul] using (mem_filter.mp mem).2.2)
      rw [if_neg h,if_neg no,mul_zero]
  change residue a N=(ArithmeticFunction.moebius g:ℝ)*∑ b ∈ classSet a g, residue b (N/g)
  rw [asRange]
  change (∑ n ∈ range (N+1), F n)=_
  rw [restr]
  simp_rw [row]
  rw [← mul_sum]
  congr 1
  simp_rw [asRange]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp


private theorem prefixIdentity {q : ℕ} (a : ZMod q) (N : ℕ) :
    fiber a N (weight true N) = 2 * GRH.OneSidedMoebius.residue a N.sqrt -
      GRH.OneSidedMoebius.residue a N := by
  classical
  let f := fun k : ℕ => if (k : ZMod q) = a then (ArithmeticFunction.moebius k : ℝ) else 0
  have hset : (range (N+1)).filter (fun k => k ≤ N.sqrt) = range (N.sqrt+1) := by
    ext k
    simp only [mem_filter, mem_range]
    have := Nat.sqrt_le_self N
    omega
  have hp : (∑ k ∈ range (N+1), if k ≤ N.sqrt then f k else 0) =
      GRH.OneSidedMoebius.residue a N.sqrt := by
    rw [← sum_filter, hset]
    rfl
  unfold fiber
  calc
    _ = ∑ k ∈ range (N+1), (2 * (if k ≤ N.sqrt then f k else 0) - f k) := by
      apply sum_congr rfl
      intro k _
      by_cases hr : (k : ZMod q) = a <;> by_cases hk : k ≤ N.sqrt <;>
        simp [f,weight,hr,hk,Nat.lt_of_not_ge,not_lt.mpr]
      all_goals ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, hp]; rfl


private theorem sameResidue {q : ℕ} (a : ZMod q) (N : ℕ) :
    GRH.OneSidedMoebius.residue a N = residue a N := by
  have he : range (N+1) = insert 0 (Ioc 0 N) := by ext n; simp
  unfold GRH.OneSidedMoebius.residue residue
  rw [he,sum_insert (by simp)]
  simp


private theorem allResidues (E : Exponent) (q : ℕ) [NeZero q] {c K : ℝ} (hc : 0<c) (hK : 0≤K)
    (hred : ∀ (a : ZMod q), IsUnit a → ∀ N : ℕ, W E c N*|residue a N| ≤ K*((N:ℝ)+1)) :
    ∃ F : ℝ, 0≤F ∧ ∀ (a : ZMod q) (N : ℕ), W E c N*|residue a N| ≤ F*((N:ℝ)+1) := by
  classical
  let Fq := Real.exp (c*Real.log q)
  have hE : 0<Fq := Real.exp_pos _
  refine ⟨Fq*q*K,by positivity,?_⟩
  intro a N
  let g := a.val.gcd q
  let y := N/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have hgq : g≤q := Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right ..)
  have hy : y≤N := Nat.div_le_self .. 
  have hlog : 0≤Real.log (g:ℝ) := Real.log_nonneg (by exact_mod_cast hg)
  have hscale := logDiv N g hg
  have shift : vkRadius E N ≤ vkRadius E y + Real.log (g:ℝ) := by
    change scale N ≤ scale y + _ at hscale
    let t := Real.log (g:ℝ)
    have hy0 : 0 < scale y := lt_of_lt_of_le zero_lt_one (scaleOne y)
    have ea : 0 ≤ E.val := by linarith only [E.property.1]
    have eb : E.val ≤ 1 := by linarith only [E.property.2]
    have ratio : 1 ≤ 1+t/scale y := by linarith only [div_nonneg hlog hy0.le]
    have scaleCap : scale N ≤ scale y*(1+t/scale y) := by
      have hz : scale y*(t/scale y)=t := by field_simp
      linarith only [hscale,hz,show scale y*(1+t/scale y)=scale y+scale y*(t/scale y) by ring]
    have radCap : vkRadius E y ≤ scale y :=
      (Real.rpow_le_rpow_of_exponent_le (scaleOne y) eb).trans_eq (Real.rpow_one _)
    calc vkRadius E N ≤ (scale y*(1+t/scale y))^E.val := Real.rpow_le_rpow (le_trans zero_le_one (scaleOne N)) scaleCap ea
      _ = vkRadius E y*(1+t/scale y)^E.val := Real.mul_rpow hy0.le (le_trans zero_le_one ratio)
      _ ≤ vkRadius E y*(1+t/scale y) := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ratio eb).trans_eq (Real.rpow_one _)) (rpos E y).le
      _ ≤ _ := by
        have hz : scale y*(t/scale y)=t := by field_simp
        linarith only [mul_le_mul_of_nonneg_right radCap (div_nonneg hlog hy0.le),hz,show vkRadius E y*(1+t/scale y)=vkRadius E y+vkRadius E y*(t/scale y) by ring]
  have hlogq := Real.log_le_log (by exact_mod_cast hg : 0<(g:ℝ)) (show (g:ℝ)≤q by exact_mod_cast hgq)
  have hweight : W E c N ≤ Fq*W E c y := by
    unfold W;dsimp [Fq];rw [← Real.exp_add];apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (show vkRadius E N≤Real.log q+vkRadius E y by linarith only [shift,hlogq]) hc.le
    linarith only [hh,mul_add c (Real.log q) (vkRadius E y)]
  have hmu : |(ArithmeticFunction.moebius g:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=g)
  have hdec : |residue a N| ≤ ∑ b ∈ classSet a g, |residue b y| := by
    rw [decompose a N,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hmu).trans
    exact abs_sum_le_sum_abs _ _
  have hcard : ((classSet a g).card:ℝ)≤q := by
    exact_mod_cast ((card_le_card (subset_univ (classSet a g))).trans_eq (by simp))
  have hrows : W E c y*(∑ b ∈ classSet a g, |residue b y|) ≤ (q:ℝ)*K*((N:ℝ)+1) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _b ∈ classSet a g, K*((N:ℝ)+1) := by
            apply sum_le_sum;intro b hb
            exact (hred b (mem_filter.mp hb).2.1 y).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hy) hK)
      _ = ((classSet a g).card:ℝ)*(K*((N:ℝ)+1)) := by simp
      _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_right hcard (by positivity)
  calc _ ≤ (Fq*W E c y)*(∑ b ∈ classSet a g, |residue b y|) := mul_le_mul hweight hdec (abs_nonneg _) (mul_nonneg hE.le (wp E c y).le)
    _ ≤ _ := by rw [mul_assoc];exact (mul_le_mul_of_nonneg_left hrows hE.le).trans_eq (by ring)

private theorem centered (E : Exponent) (q : ℕ) [NeZero q] {c F H : ℝ} (hc : 0<c) (hF : 0≤F) (hH : 0≤H)
    (hr : ∀ (a : ZMod q) (N : ℕ), W E c N*|residue a N| ≤ F*((N:ℝ)+1))
    (hh : ∀ U : ℕ, W E (c/2) U*|GRH.reducedMoebiusHarmonic q U| ≤ H) (a : ZMod q) (N : ℕ) :
    |GRH.centeredMoebiusBilinear q a N| *W E (c/2) N ≤ (3*F+H^2)*((N:ℝ)+1) := by
  let d := c/2
  have hd : 0<d := by dsimp [d];positivity
  have hhalf : d+d=c := by dsimp [d];ring
  have hw : W E d N ≤ W E c N.sqrt := by
    unfold W;apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (squareRootIndex E N) hd.le;dsimp [d] at *;linarith only [h]
  have hw2 : W E d N ≤ (W E d N.sqrt)^2 := by rw [pow_two,←addRate E,hhalf];exact hw
  have h0 := (GRH.centered_moebius_uniform_large_modulus_range q a N).1
  rw [prefixIdentity,sameResidue,sameResidue] at h0
  have he : GRH.centeredMoebiusBilinear q a N =
      (2*residue a N.sqrt-residue a N)-correction q N := by linarith only [h0]
  have hcorrpos : 0≤correction q N := by unfold correction;positivity
  have hab : |GRH.centeredMoebiusBilinear q a N| ≤ 2*|residue a N.sqrt|+|residue a N|+correction q N := by
    rw [he]
    exact (abs_sub ..).trans (by
      rw [abs_of_nonneg hcorrpos];apply add_le_add_left
      simpa [abs_mul] using abs_sub (2*residue a N.sqrt) (residue a N))
  have hsmall : W E d N*|residue a N.sqrt| ≤ F*((N:ℝ)+1) :=
    (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans
      ((hr a N.sqrt).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ (Nat.sqrt_le_self N)) hF))
  have hlarge := (mul_le_mul_of_nonneg_right (rateMono E (show d≤c by dsimp [d];linarith) N) (abs_nonneg _)).trans (hr a N)
  have hq : (1:ℝ)≤q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hNq : (N:ℝ)/q ≤ (N:ℝ)+1 := by
    apply (div_le_iff₀ (show 0<(q:ℝ) by linarith)).2
    exact (show (N:ℝ) ≤ (N:ℝ)+1 by linarith).trans (le_mul_of_one_le_right (by positivity) hq)
  have hcorr : W E d N*correction q N ≤ ((N:ℝ)+1)*H^2 := by
    unfold correction
    have hh2 := sq_le_sq' (by linarith only [mul_nonneg (wp E d N.sqrt).le (abs_nonneg (GRH.reducedMoebiusHarmonic q N.sqrt)),hH] : -H ≤ W E d N.sqrt*|GRH.reducedMoebiusHarmonic q N.sqrt|) (hh N.sqrt)
    rw [mul_pow,sq_abs] at hh2
    calc _ = (N:ℝ)/q*(W E d N*(GRH.reducedMoebiusHarmonic q N.sqrt)^2) := by ring
      _ ≤ _ := mul_le_mul hNq ((mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)).trans hh2) (mul_nonneg (wp E d N).le (sq_nonneg _)) (by positivity)
  change _ * W E d N ≤ _
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left hab (wp E _ _).le).trans
  linarith only [hsmall,hlarge,hcorr,show W E d N*(2*|residue a N.sqrt|+|residue a N|+correction q N)=
    2*(W E d N*|residue a N.sqrt|)+W E d N*|residue a N|+W E d N*correction q N by ring]

private theorem momentBounds (E : Exponent) (q : ℕ) [NeZero q] (a : ZMod q) {c C : ℝ}
    (cp : 0 < c) (c1 : c ≤ 1) (hs : ∀ n, |GRH.centeredMoebiusBilinear q a n| * W E c n ≤ C*((n:ℝ)+1)) :
    (∀ k : ℕ, 0 ≤ moment q a k ∧ moment q a k ≤ C*((⌈(k:ℝ)/E.val⌉₊).factorial:ℝ)/(c^2)^k) ∧
    ∀ t : ℝ, 0 < t → t < c^2 → Summable (fun k : ℕ =>
      moment q a k*t^k/((⌈(k:ℝ)/E.val⌉₊).factorial:ℝ)) := by
  let r := c^2
  have rp : 0 < r := pow_pos cp _
  have ep : 0 < E.val := by linarith only [E.property.1]
  have pos (k n : ℕ) : 0 ≤ coefficient q a k n := by
    unfold coefficient
    exact mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (pow_nonneg (Real.log_nonneg (by simp)) k)
  have bounded := GRH.all_logarithmic_orders_for_centered_bilinear_and_rational_sums.2.2 q a
  have m0 (k : ℕ) : 0 ≤ moment q a k := (pos k 0).trans (le_ciSup (bounded k) 0)
  have mk (k : ℕ) : moment q a k ≤ C*((⌈(k:ℝ)/E.val⌉₊).factorial:ℝ)/r^k := by
    apply ciSup_le
    intro n
    let m := ⌈(k:ℝ)/E.val⌉₊
    let u := vkRadius E n
    let b := |GRH.centeredMoebiusBilinear q a n|/((n:ℝ)+1)
    have bp : 0 ≤ b := div_nonneg (abs_nonneg _) (by positivity)
    have up : 0 ≤ u := (rpos E n).le
    have cn : b*Real.exp (c*u) ≤ C := by
      dsimp only [b];rw [div_mul_eq_mul_div];apply (div_le_iff₀ (by positivity)).mpr
      exact hs n
    have fp : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
    have ee := (div_le_iff₀ fp).mp (Real.pow_div_factorial_le_exp (c*u) (mul_nonneg cp.le up) m)
    have mUpper : m ≤ 2*k := by
      apply Nat.ceil_le.mpr;apply (div_le_iff₀ ep).2;push_cast
      nlinarith only [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (show 0 ≤ 2*E.val-1 by linarith only [E.property.1])]
    have mLower : (k:ℝ) ≤ E.val*(m:ℝ) := by
      have hh := (div_le_iff₀ ep).1 (Nat.le_ceil ((k:ℝ)/E.val))
      simpa [m,mul_comm] using hh
    have l0 := Real.log_nonneg (by simp : (1:ℝ)≤(n:ℝ)+1)
    have l : (Real.log ((n:ℝ)+1))^k ≤ u^m := by
      calc _ ≤ (scale n)^k := pow_le_pow_left₀ l0 (by unfold scale;linarith) _
        _ = (scale n)^(k:ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (scale n)^(E.val*(m:ℝ)) := Real.rpow_le_rpow_of_exponent_le (scaleOne n) mLower
        _ = u^m := by rw [Real.rpow_mul (le_trans zero_le_one (scaleOne n)),Real.rpow_natCast];rfl
    have rr : r^k ≤ c^m := by rw [show r^k=c^(2*k) from (pow_mul c 2 k).symm];exact pow_le_pow_of_le_one cp.le c1 mUpper
    apply (le_div_iff₀ (pow_pos rp _)).mpr
    change b*Real.log ((n:ℝ)+1)^k*r^k ≤ C*(m.factorial:ℝ)
    rw [mul_pow] at ee
    calc _ ≤ b*u^m*c^m := mul_le_mul (mul_le_mul_of_nonneg_left l bp) rr (pow_nonneg rp.le _) (mul_nonneg bp (pow_nonneg up _))
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ee bp,mul_le_mul_of_nonneg_right cn fp.le]
  refine ⟨fun k => ⟨m0 k,mk k⟩,?_⟩
  intro t tp tr
  have geo := (summable_geometric_of_lt_one (div_nonneg tp.le rp.le) ((div_lt_one rp).mpr tr)).mul_left C
  apply Summable.of_nonneg_of_le _ _ geo
  · intro k;exact div_nonneg (mul_nonneg (m0 k) (pow_nonneg tp.le _)) (Nat.cast_nonneg _)
  · intro k
    let m := ⌈(k:ℝ)/E.val⌉₊
    have fp : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
    calc _ ≤ (C*(m.factorial:ℝ)/r^k)*t^k/m.factorial :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mk k) (pow_nonneg tp.le _)) fp.le
      _ = C*(t^k/r^k) := by field_simp [fp.ne',pow_ne_zero k rp.ne']
      _ = C*(t/r)^k := congrArg (C*·) (div_pow t r k).symm

theorem solution (q : ℕ) [NeZero q] (α : ℝ) (ha : 1/2 < α) (hb : α < 3/5) :
    ∃ c : ℝ, 0<c ∧ ∃ K : ℝ, 0≤K ∧
      (∀ (χ : DirichletCharacter ℂ q) (N : ℕ),
        Real.exp (c*(1+Real.log ((N:ℝ)+1))^α) *
          ‖∑ n ∈ Finset.Icc 1 N, χ n*(ArithmeticFunction.moebius n:ℂ)‖ ≤ K*((N:ℝ)+1)) ∧
      (∀ (a : ZMod q) (N : ℕ), |GRH.centeredMoebiusBilinear q a N| *
        Real.exp (c*(1+Real.log ((N:ℝ)+1))^α) ≤ K*((N:ℝ)+1)) ∧
      ∀ a : ZMod q, (∀ k : ℕ, 0≤GRH.LogMoments.moment q a k ∧
        GRH.LogMoments.moment q a k ≤ K*((⌈(k:ℝ)/α⌉₊).factorial:ℝ)/(c^2)^k) ∧
        ∀ t : ℝ, 0<t → t<c^2 → Summable (fun k : ℕ =>
          GRH.LogMoments.moment q a k*t^k/((⌈(k:ℝ)/α⌉₊).factorial:ℝ)) := by
  classical
  let E : Exponent := ⟨α,ha,hb⟩
  obtain ⟨c,hc,K,hK,ht⟩ := allTwists E q
  have hkr : 0 ≤ (Fintype.card (DirichletCharacter ℂ q):ℝ)*K := by positivity
  obtain ⟨F,hF,hr⟩ := allResidues E q hc hkr (fun a ha n => ordinaryResidue E q hK ht a ha n)
  have hp (n : ℕ) : W E c n*|principalPrefix q n| ≤ K*((n:ℝ)+1) := by
    have h := ht 1 n;rw [←principalCharacterSum,Complex.norm_real,Real.norm_eq_abs] at h;exact h
  obtain ⟨H,hH,hh⟩ := reciprocalTail E q hc hK hp
  let B := max K (3*F+H^2)
  have hB : 0≤B := hK.trans (le_max_left _ _)
  have hd : 0<c/2 := by positivity
  have hfinal (a : ZMod q) (N : ℕ) : |GRH.centeredMoebiusBilinear q a N| *W E (c/2) N ≤ B*((N:ℝ)+1) :=
    (centered E q hc hF hH hr hh a N).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  let d := min (c/2) 1
  have dp : 0 < d := lt_min hd one_pos
  have dc : d ≤ c/2 := min_le_left _ _
  have hf (a : ZMod q) (N : ℕ) : |GRH.centeredMoebiusBilinear q a N| * W E d N ≤ B*((N:ℝ)+1) :=
    (mul_le_mul_of_nonneg_left (rateMono E dc N) (abs_nonneg _)).trans (hfinal a N)
  refine ⟨d,dp,B,hB,?_,hf,fun a => momentBounds E q a dp (min_le_right _ _) (hf a)⟩
  intro χ N
  exact (mul_le_mul_of_nonneg_right (rateMono E (dc.trans (by linarith : c/2 ≤ c)) N) (norm_nonneg _)).trans
    ((ht χ N).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
