-- Prove2me | solution 1 for FranklKupavskii2022.EMC.lpBound_le_large
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:11:09.275171+00:00
-- url     : https://prove2.me/submissions/c1665b88-e947-4c7e-ba4d-69bc85b6d2b9

import Mathlib
import Definitions.hex_0c.hex_5d.Def_FranklKupavskii2022_EMC_layerLP

open FranklKupavskii2022.EMC

namespace ASY

def αQ (i : ℕ) : ℚ := 3/5*((i:ℚ)+1)*i - (i:ℚ)*((i:ℚ)-1)/2 - 9/50*((i:ℚ)+1)^2
def βQ (i : ℕ) : ℚ := 9/50*((i:ℚ)+1)^2*i - ((i:ℚ)-1)*i*(2*i-1)/12
def ebarQ (i : ℕ) : ℚ := if i ≤ 9 then αQ i / 151 + βQ i / 151^2 else 0
def FQ (i : ℕ) : ℚ := 1 / (1 - ebarQ i)
def rbar : ℚ := 5488117/10000000
def eQ : ℚ := 27182818286/10000000000
def ellQ : ℚ := 5486139/10000000
def xQ : ℚ := 3000/4997
def qQ (i : ℕ) : ℚ := ((i:ℚ)-3)/(4*i) * (2001/2000)^(i+1) * (i:ℚ)^(i+1) /
    (((i+1).factorial : ℚ) * (4997/3000)^i) * rbar^(i+1) * FQ i
def sumQ : ℕ → ℚ
  | 0 => 0
  | n + 1 => sumQ n + qQ (n + 4)
def q0 : ℚ := 2001/2000 * eQ * rbar / (4997/3000)
def TQ : ℚ := 1/4 * (2001/2000) * rbar * q0^101 / (1 - q0)
def ΛQ : ℚ := 3/4 * (1 - ellQ * (1 - xQ^2/(151 - xQ)))

theorem final_ineq : ΛQ + sumQ 97 + TQ ≤ 399/1000 := by decide +kernel

noncomputable def q0R : ℝ := 2001/2000 * (27182818286/10000000000) * (5488117/10000000) / (4997/3000)

lemma one_sub_le_exp' (z : ℝ) (h0 : 0 ≤ z) (h1 : z < 1) :
    1 - z ≤ Real.exp (-z - z^2/2) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := z) (by rw [abs_lt]; constructor <;> linarith)
  have hle := sum_le_hasSum (Finset.range 2)
    (fun n _ => div_nonneg (pow_nonneg h0 _) (by positivity)) hs
  simp [Finset.sum_range_succ] at hle
  have hpos : 0 < 1 - z := by linarith
  calc 1 - z = Real.exp (Real.log (1 - z)) := (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

lemma desc_bound (K : ℕ) (hK : 0 < K) : ∀ m : ℕ, m ≤ K →
    (K.descFactorial m : ℝ) / (K:ℝ)^m ≤
      Real.exp (-((m:ℝ)*((m:ℝ)-1)/(2*K) + ((m:ℝ)-1)*m*(2*m-1)/(12*(K:ℝ)^2))) := by
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have e : (K.descFactorial (m+1) : ℝ) / (K:ℝ)^(m+1) =
        (1 - (m:ℝ)/K) * ((K.descFactorial m : ℝ) / (K:ℝ)^m) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ]
      field_simp
    rw [e]
    have hz0 : (0:ℝ) ≤ (m:ℝ)/K := by positivity
    have hz1 : (m:ℝ)/K < 1 := by
      rw [div_lt_one hKr]; exact_mod_cast (by omega : m < K)
    have h1 := one_sub_le_exp' _ hz0 hz1
    calc (1 - (m:ℝ)/K) * ((K.descFactorial m : ℝ) / (K:ℝ)^m)
        ≤ Real.exp (-((m:ℝ)/K) - ((m:ℝ)/K)^2/2) *
          Real.exp (-((m:ℝ)*((m:ℝ)-1)/(2*K) + ((m:ℝ)-1)*m*(2*m-1)/(12*(K:ℝ)^2))) :=
          mul_le_mul h1 ih' (by positivity) (Real.exp_pos _).le
      _ = _ := by
          rw [← Real.exp_add]; congr 1; push_cast; field_simp; ring

lemma alpha_cast (i : ℕ) : (αQ i : ℝ) =
    3/5*((i:ℝ)+1)*i - (i:ℝ)*((i:ℝ)-1)/2 - 9/50*((i:ℝ)+1)^2 := by
  simp only [αQ]; push_cast; ring

lemma beta_cast (i : ℕ) : (βQ i : ℝ) =
    9/50*((i:ℝ)+1)^2*i - ((i:ℝ)-1)*i*(2*i-1)/12 := by
  simp only [βQ]; push_cast; ring

lemma P_bound (K i : ℕ) (hK : 151 ≤ K) (hiK : i ≤ K) :
    (K.descFactorial i : ℝ) / (K:ℝ)^i * (1 - ((i:ℝ)+1)/(5/3*(K:ℝ)))^(K-i) ≤
      Real.exp (-(3/5*((i:ℝ)+1)) + ((αQ i : ℝ)/K + (βQ i : ℝ)/(K:ℝ)^2)) := by
  have hKr : (151:ℝ) ≤ K := by exact_mod_cast hK
  have hKp : (0:ℝ) < K := by linarith
  have hiKr : (i:ℝ) ≤ K := by exact_mod_cast hiK
  have h1 := desc_bound K (by omega) i hiK
  set w : ℝ := ((i:ℝ)+1)/(5/3*(K:ℝ)) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w < 1 := by rw [hw, div_lt_one (by positivity)]; linarith
  have h2 : (1 - w)^(K-i) ≤ Real.exp (((K-i : ℕ):ℝ) * (-w - w^2/2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (one_sub_le_exp' w hw0 hw1) _
  calc _ ≤ Real.exp (-((i:ℝ)*((i:ℝ)-1)/(2*K) + ((i:ℝ)-1)*i*(2*i-1)/(12*(K:ℝ)^2))) *
          Real.exp (((K-i : ℕ):ℝ) * (-w - w^2/2)) :=
        mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add]; congr 1
        rw [Nat.cast_sub hiK, hw, alpha_cast, beta_cast]
        field_simp; ring

lemma expE_le (K i : ℕ) (hK : 151 ≤ K) (hi : 4 ≤ i) (hiK : i ≤ K) :
    Real.exp ((αQ i : ℝ)/K + (βQ i : ℝ)/(K:ℝ)^2) ≤ (FQ i : ℝ) := by
  have hKr : (151:ℝ) ≤ K := by exact_mod_cast hK
  have hKp : (0:ℝ) < K := by linarith
  by_cases h9 : i ≤ 9
  · have hα : (0:ℚ) ≤ αQ i := by interval_cases i <;> norm_num [αQ]
    have hβ : (0:ℚ) ≤ βQ i := by interval_cases i <;> norm_num [βQ]
    have hlt : ebarQ i < 1 := by interval_cases i <;> norm_num [ebarQ, αQ, βQ]
    have hαr : (0:ℝ) ≤ αQ i := by exact_mod_cast hα
    have hβr : (0:ℝ) ≤ βQ i := by exact_mod_cast hβ
    have hltr : (ebarQ i : ℝ) < 1 := by exact_mod_cast hlt
    have he : (ebarQ i : ℝ) = (αQ i : ℝ)/151 + (βQ i : ℝ)/151^2 := by
      simp only [ebarQ, if_pos h9]; push_cast; ring
    have hF : (FQ i : ℝ) = 1 / (1 - (ebarQ i : ℝ)) := by simp only [FQ]; push_cast; ring
    have hE : (αQ i : ℝ)/K + (βQ i : ℝ)/(K:ℝ)^2 ≤ (ebarQ i : ℝ) := by
      rw [he]
      have h1 : (αQ i : ℝ)/K ≤ (αQ i : ℝ)/151 :=
        div_le_div_of_nonneg_left hαr (by norm_num) hKr
      have h2 : (βQ i : ℝ)/(K:ℝ)^2 ≤ (βQ i : ℝ)/151^2 :=
        div_le_div_of_nonneg_left hβr (by norm_num) (by nlinarith)
      linarith
    rw [hF]
    calc Real.exp _ ≤ Real.exp (ebarQ i : ℝ) := Real.exp_le_exp.mpr hE
      _ ≤ 1 / (1 - (ebarQ i : ℝ)) := by
        rw [le_div_iff₀ (by linarith)]
        have := Real.add_one_le_exp (-(ebarQ i : ℝ))
        calc Real.exp (ebarQ i : ℝ) * (1 - (ebarQ i : ℝ))
            ≤ Real.exp (ebarQ i : ℝ) * Real.exp (-(ebarQ i : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
  · have hF : FQ i = 1 := by simp [FQ, ebarQ, h9]
    rw [hF, Rat.cast_one, Real.exp_le_one_iff]
    have key : (αQ i : ℝ) * K + βQ i ≤ 0 := by
      by_cases h20 : i ≤ 20
      · have hα : αQ i ≤ 0 := by interval_cases i <;> norm_num [αQ]
        have hb : 151 * αQ i + βQ i ≤ 0 := by interval_cases i <;> norm_num [αQ, βQ]
        have hαr : (αQ i : ℝ) ≤ 0 := by exact_mod_cast hα
        have hbr : 151 * (αQ i : ℝ) + βQ i ≤ 0 := by exact_mod_cast hb
        nlinarith
      · rw [alpha_cast, beta_cast]
        have hi21 : (21:ℝ) ≤ i := by exact_mod_cast (by omega : 21 ≤ i)
        have hiKr : (i:ℝ) ≤ K := by exact_mod_cast hiK
        have hα : 3/5*((i:ℝ)+1)*i - (i:ℝ)*((i:ℝ)-1)/2 - 9/50*((i:ℝ)+1)^2 ≤ 0 := by
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ i - 9) (by linarith : (0:ℝ) ≤ i - 1/4)]
        nlinarith [mul_le_mul_of_nonpos_left hiKr hα,
          mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ i) (by linarith : (0:ℝ) ≤ i))
            (by linarith : (0:ℝ) ≤ i - 21)]
    have : (αQ i : ℝ)/K + (βQ i : ℝ)/(K:ℝ)^2 = ((αQ i : ℝ) * K + βQ i)/(K:ℝ)^2 := by
      field_simp
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg key (by positivity)

lemma term_eq (K i : ℕ) : lpTerm K i =
    (((i:ℝ) - 3)/(4*i) * (2001/2000:ℝ)^(i+1) *
      ((i:ℝ)^(i+1) / (((i+1).factorial:ℝ) * (4997/3000:ℝ)^i))) *
    ((K.descFactorial i : ℝ)/(K:ℝ)^i * (1 - ((i:ℝ)+1)/(5/3*(K:ℝ)))^(K-i)) := by
  unfold lpTerm; ring

lemma qQ_cast (i : ℕ) : (qQ i : ℝ) =
    (((i:ℝ) - 3)/(4*i) * (2001/2000:ℝ)^(i+1) *
      ((i:ℝ)^(i+1) / (((i+1).factorial:ℝ) * (4997/3000:ℝ)^i))) *
    ((5488117/10000000:ℝ)^(i+1) * (FQ i : ℝ)) := by
  simp only [qQ, rbar]; push_cast; ring

lemma exp_neg_rbar : Real.exp (-3/5) ≤ 5488117/10000000 := by
  have h := Real.exp_bound (x := -3/5) (by norm_num [abs_div]) (n := 10) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_le] at h
  linarith [h.2]

lemma exp_lb_ell : (5486139/10000000:ℝ) ≤ Real.exp (-(3000/4997)) := by
  have h := Real.exp_bound (x := -(3000/4997)) (by norm_num [abs_div]) (n := 10) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_le] at h
  linarith [h.1]

lemma term_le (K i : ℕ) (hK : 151 ≤ K) (hi : 4 ≤ i) (hiK : i ≤ K) :
    lpTerm K i ≤ (qQ i : ℝ) := by
  rw [term_eq, qQ_cast]
  have hi4 : (4:ℝ) ≤ i := by exact_mod_cast hi
  have hC : 0 ≤ ((i:ℝ) - 3)/(4*i) * (2001/2000:ℝ)^(i+1) *
      ((i:ℝ)^(i+1) / (((i+1).factorial:ℝ) * (4997/3000:ℝ)^i)) :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity))
      (by positivity)
  apply mul_le_mul_of_nonneg_left _ hC
  refine (P_bound K i hK hiK).trans ?_
  rw [Real.exp_add]
  apply mul_le_mul _ (expE_le K i hK hi hiK) (Real.exp_pos _).le (by positivity)
  have : -(3/5*((i:ℝ)+1)) = ((i+1 : ℕ):ℝ) * (-3/5) := by push_cast; ring
  rw [this, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_rbar _

lemma tail_q (i : ℕ) (hi : 10 ≤ i) :
    (qQ i : ℝ) ≤ 1/4 * (2001/2000) * (5488117/10000000) * q0R^i := by
  rw [qQ_cast]
  have hF : FQ i = 1 := by simp [FQ, ebarQ, show ¬ i ≤ 9 by omega]
  rw [hF, Rat.cast_one, mul_one]
  have hir : (10:ℝ) ≤ i := by exact_mod_cast hi
  have h1 : ((i:ℝ) - 3)/(4*i) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : (i:ℝ)^(i+1) / ((i+1).factorial:ℝ) ≤ (27182818286/10000000000:ℝ)^i := by
    have hf : ((i+1).factorial : ℝ) = ((i:ℝ)+1) * (i.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h3 : (i:ℝ)^i / (i.factorial : ℝ) ≤ Real.exp i :=
      Real.pow_div_factorial_le_exp _ (by positivity) _
    have h4 : Real.exp (i:ℝ) ≤ (27182818286/10000000000:ℝ)^i := by
      have := Real.exp_nat_mul 1 i
      rw [mul_one] at this; rw [this]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    have h5 : (i:ℝ)^(i+1) / ((i+1).factorial:ℝ) ≤ (i:ℝ)^i / (i.factorial : ℝ) := by
      rw [hf, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (i:ℝ)^i * (i.factorial:ℝ) := by positivity
      nlinarith
    linarith
  calc _ = ((i:ℝ)-3)/(4*i) * ((i:ℝ)^(i+1)/((i+1).factorial:ℝ)) *
        ((2001/2000:ℝ)^(i+1) * (5488117/10000000:ℝ)^(i+1) / (4997/3000:ℝ)^i) := by ring
    _ ≤ 1/4 * (27182818286/10000000000:ℝ)^i *
        ((2001/2000:ℝ)^(i+1) * (5488117/10000000:ℝ)^(i+1) / (4997/3000:ℝ)^i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by norm_num))
          (by positivity)
    _ = _ := by simp only [q0R, div_pow, mul_pow]; ring

lemma lambda_le (K : ℕ) (hK : 151 ≤ K) :
    3/4 * (1 - (1 - 1/(4997/3000*(K:ℝ)))^K) ≤
      3/4 * (1 - 5486139/10000000 * (1 - (3000/4997:ℝ)^2/(151 - 3000/4997))) := by
  have hKr : (151:ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (K:ℝ) ≠ 0 := by positivity
  have hy : 1/(4997/3000*(K:ℝ)) = (3000/4997:ℝ)/K := by field_simp
  rw [hy]
  generalize hx : (3000/4997:ℝ) = x
  have hx0 : 0 < x := by rw [← hx]; norm_num
  have hx1 : x < 1 := by rw [← hx]; norm_num
  have hKx : 0 < (K:ℝ) - x := by linarith
  have hy0 : 0 < 1 - x/K := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hy0
  have e1 : (K:ℝ) * (1 - (1 - x/K)⁻¹) = -x - x^2/((K:ℝ) - x) := by
    have : (1 - x/K) = ((K:ℝ) - x)/K := by field_simp
    rw [this, inv_div]
    field_simp; ring
  have hpow : (1 - x/K)^K = Real.exp (K * Real.log (1 - x/K)) := by
    rw [Real.exp_nat_mul, Real.exp_log hy0]
  have h1 : Real.exp (-x - x^2/((K:ℝ)-x)) ≤ (1 - x/K)^K := by
    rw [hpow]; apply Real.exp_le_exp.mpr
    rw [← e1]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have h2 : Real.exp (-x) * (1 - x^2/((K:ℝ)-x)) ≤ Real.exp (-x - x^2/((K:ℝ)-x)) := by
    rw [sub_eq_add_neg (-x), Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (-(x^2/((K:ℝ)-x)))]
  have h3 : x^2/((K:ℝ)-x) ≤ x^2/(151 - x) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have h4 : 0 ≤ 1 - x^2/(151 - x) := by
    rw [sub_nonneg, div_le_one (by linarith)]; nlinarith
  have hell : (5486139/10000000:ℝ) ≤ Real.exp (-x) := by rw [← hx]; exact exp_lb_ell
  have h5 : (5486139/10000000:ℝ) * (1 - x^2/(151 - x)) ≤ Real.exp (-x) * (1 - x^2/((K:ℝ)-x)) :=
    mul_le_mul hell (by linarith) h4 (Real.exp_pos _).le
  linarith

lemma sumQ_range (n : ℕ) : sumQ n = ∑ k ∈ Finset.range n, qQ (k+4) := by
  induction n with
  | zero => simp [sumQ]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma sumQ_eq : ∑ i ∈ Finset.Ico 4 101, qQ i = sumQ 97 := by
  rw [Finset.sum_Ico_eq_sum_range, sumQ_range]
  apply Finset.sum_congr rfl; intro k _; rw [add_comm]

lemma TQ_cast : (TQ : ℝ) = 1/4*(2001/2000)*(5488117/10000000) * (q0R^101/(1 - q0R)) := by
  simp only [TQ, q0, eQ, rbar, q0R]; push_cast; ring

end ASY

open ASY in
theorem solution : ∀ K : ℕ, 151 ≤ K → lpBound K ≤ 399 / 1000 := by
  intro K hK
  unfold lpBound
  have hs : Finset.Icc 4 K = Finset.Ico 4 (K+1) := by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hs, ← Finset.sum_Ico_consecutive _ (by norm_num : 4 ≤ 101) (show 101 ≤ K+1 by omega)]
  have hA : ∑ i ∈ Finset.Ico 4 101, lpTerm K i ≤ (sumQ 97 : ℝ) := by
    calc ∑ i ∈ Finset.Ico 4 101, lpTerm K i ≤ ∑ i ∈ Finset.Ico 4 101, (qQ i : ℝ) :=
          Finset.sum_le_sum (fun i hi => by
            rw [Finset.mem_Ico] at hi; exact term_le K i hK hi.1 (by omega))
      _ = (sumQ 97 : ℝ) := by rw [← Rat.cast_sum, sumQ_eq]
  have hq0 : 0 ≤ q0R := by norm_num [q0R]
  have hq1 : q0R < 1 := by norm_num [q0R]
  have hB : ∑ i ∈ Finset.Ico 101 (K+1), lpTerm K i ≤ (TQ : ℝ) := by
    calc _ ≤ ∑ i ∈ Finset.Ico 101 (K+1), (1/4 * (2001/2000) * (5488117/10000000) * q0R^i : ℝ) :=
          Finset.sum_le_sum (fun i hi => by
            rw [Finset.mem_Ico] at hi
            exact (term_le K i hK (by omega) (by omega)).trans (tail_q i (by omega)))
      _ = 1/4*(2001/2000)*(5488117/10000000) * ∑ i ∈ Finset.Ico 101 (K+1), q0R^i := by
          rw [Finset.mul_sum]
      _ ≤ 1/4*(2001/2000)*(5488117/10000000) * (q0R^101/(1 - q0R)) :=
          mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0 hq1) (by norm_num)
      _ = (TQ : ℝ) := TQ_cast.symm
  have hL := lambda_le K hK
  have hfin : ((ΛQ + sumQ 97 + TQ : ℚ) : ℝ) ≤ ((399/1000 : ℚ) : ℝ) := Rat.cast_le.mpr final_ineq
  have hΛ : (ΛQ : ℝ) = 3/4 * (1 - 5486139/10000000 * (1 - (3000/4997:ℝ)^2/(151 - 3000/4997))) := by
    simp only [ΛQ, ellQ, xQ]; push_cast; ring
  push_cast at hfin
  linarith
