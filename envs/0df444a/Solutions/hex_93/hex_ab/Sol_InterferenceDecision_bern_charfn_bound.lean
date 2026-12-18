-- Prove2me | solution 1 for InterferenceDecision.bern_charfn_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:26:04.513482+00:00
-- url     : https://prove2.me/submissions/2a1ab224-a486-4cd0-861b-2be669b33ba3

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace LLNp

open Complex

lemma prod_sub_prod_le {ι : Type*} (s : Finset ι) (u v : ι → ℂ) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖u i - v i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 : u j * ∏ i ∈ s, u i - v j * ∏ i ∈ s, v i =
        u j * (∏ i ∈ s, u i - ∏ i ∈ s, v i) + (u j - v j) * ∏ i ∈ s, v i := by ring
    rw [h1]
    have hpv : ‖∏ i ∈ s, v i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun i hi => hv i (Finset.mem_insert_of_mem hi))
    have huj : ‖u j‖ ≤ 1 := hu j (Finset.mem_insert_self _ _)
    have ih' := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
      (fun i hi => hv i (Finset.mem_insert_of_mem hi))
    calc _ ≤ ‖u j‖ * ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ + ‖u j - v j‖ * ‖∏ i ∈ s, v i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ 1 * (∑ i ∈ s, ‖u i - v i‖) + ‖u j - v j‖ * 1 := by
          gcongr
      _ = _ := by ring

lemma taylor_expI (x : ℝ) :
    ‖exp ((x : ℂ) * I) - (1 + (x : ℂ) * I - (x : ℂ) ^ 2 / 2)‖ ≤ |x| ^ 3 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((x : ℂ) * I) 3
  have hn : ‖(x : ℂ) * I‖ = |x| := by simp
  rw [hn] at h
  convert h using 2
  simp [Finset.sum_range_succ, Nat.factorial]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma taylor_exp_neg (y : ℝ) (hy : 0 ≤ y) :
    ‖((1 - y : ℝ) : ℂ) - exp ((-y : ℝ) : ℂ)‖ ≤ y ^ 2 * Real.exp y := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-y : ℝ) : ℂ) 2
  have hn : ‖((-y : ℝ) : ℂ)‖ = y := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hy]
  rw [hn] at h
  have e : (∑ m ∈ Finset.range 2, ((-y : ℝ) : ℂ) ^ m / (m.factorial : ℂ)) = ((1 - y : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ]; ring
  rw [e] at h
  rw [norm_sub_rev]
  exact h

end LLNp

open LLNp InterferenceDecision Complex

theorem solution (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ c : Fin N → ℝ, (∀ i, |c i| ≤ 1) →
      ‖∑ ζ : Fin N → Bool, (bernWeight a ζ : ℂ) *
          Complex.exp (((t * ((∑ i, (zr (ζ i) - a) * c i) / Real.sqrt N) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(t ^ 2 * (a * (1 - a)) * ((∑ i, c i ^ 2) / N)) / 2 : ℝ) : ℂ))‖ ≤
        C / Real.sqrt N := by
  refine ⟨|t| ^ 3 * (Real.exp |t| + |t| * Real.exp (t ^ 2)), ?_⟩
  intro N hN c hc
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hsq1 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hsqsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  set s : ℝ := t / Real.sqrt N with hs
  have hs_le : |s| ≤ |t| := by
    rw [hs, abs_div, abs_of_pos hsq]
    exact div_le_self (abs_nonneg _) hsq1
  -- factors
  set u : Fin N → ℂ := fun i =>
    (a : ℂ) * exp (((s * ((1 - a) * c i)) : ℝ) * I) +
      ((1 - a : ℝ) : ℂ) * exp (((s * (-a * c i)) : ℝ) * I) with hu
  set y : Fin N → ℝ := fun i => s ^ 2 * (a * (1 - a)) * c i ^ 2 / 2 with hy
  set v : Fin N → ℂ := fun i => exp ((-y i : ℝ) : ℂ) with hv
  have hsum1 : ∑ ζ : Fin N → Bool, (bernWeight a ζ : ℂ) *
      Complex.exp (((t * ((∑ i, (zr (ζ i) - a) * c i) / Real.sqrt N) : ℝ) : ℂ) * Complex.I) =
      ∏ i, u i := by
    have hu' : ∀ i, u i = ∑ b : Bool, ((bernPmf a b : ℝ) : ℂ) *
        exp (((s * ((zr b - a) * c i)) : ℝ) * I) := by
      intro i
      simp [hu, Fintype.sum_bool, bernPmf, zr]
    simp_rw [hu']
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun ζ _ => ?_)
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    · simp [bernWeight]
    · rw [← Finset.sum_mul, ← Complex.ofReal_sum]
      congr 2
      rw [Finset.sum_div, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl (fun i _ => by rw [hs]; ring))
  have hsum2 : Complex.exp (((-(t ^ 2 * (a * (1 - a)) * ((∑ i, c i ^ 2) / N)) / 2 : ℝ) : ℂ)) =
      ∏ i, v i := by
    simp only [hv]
    rw [← Complex.exp_sum, ← Complex.ofReal_sum]
    congr 2
    have hs2 : s ^ 2 = t ^ 2 / N := by rw [hs, div_pow, hsqsq]
    have hterm : ∀ i, -y i = (-(t ^ 2 * (a * (1 - a))) / (2 * N)) * c i ^ 2 := by
      intro i; simp only [hy, hs2]; field_simp
    simp only [hterm]
    rw [← Finset.mul_sum]
    field_simp
  rw [hsum1, hsum2]
  have hca : ∀ i, |c i| ≤ 1 := hc
  have hu1 : ∀ i ∈ (univ : Finset (Fin N)), ‖u i‖ ≤ 1 := by
    intro i _
    simp only [hu]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha0, abs_of_pos (by linarith : (0 : ℝ) < 1 - a)]
    linarith
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i; simp only [hy]
    have : 0 ≤ a * (1 - a) := mul_nonneg ha0.le (by linarith)
    positivity
  have hv1 : ∀ i ∈ (univ : Finset (Fin N)), ‖v i‖ ≤ 1 := by
    intro i _
    simp only [hv]
    rw [Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.2 (by linarith [hy0 i])
  refine (prod_sub_prod_le _ u v hu1 hv1).trans ?_
  -- per-factor bound
  have hfac : ∀ i, ‖u i - v i‖ ≤ |s| ^ 3 * (Real.exp |t| + |t| * Real.exp (t ^ 2)) := by
    intro i
    have hci := hca i
    set x1 : ℝ := s * ((1 - a) * c i) with hx1
    set x2 : ℝ := s * (-a * c i) with hx2
    have hx1b : |x1| ≤ |s| := by
      rw [hx1, abs_mul]
      have : |(1 - a) * c i| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - a)]
        nlinarith [abs_nonneg (c i)]
      calc |s| * |(1 - a) * c i| ≤ |s| * 1 := by gcongr
        _ = |s| := mul_one _
    have hx2b : |x2| ≤ |s| := by
      rw [hx2, abs_mul]
      have : |-a * c i| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_pos ha0]
        nlinarith [abs_nonneg (c i)]
      calc |s| * |-a * c i| ≤ |s| * 1 := by gcongr
        _ = |s| := mul_one _
    have hkey : u i - ((1 - y i : ℝ) : ℂ) =
        (a : ℂ) * (exp ((x1 : ℂ) * I) - (1 + (x1 : ℂ) * I - (x1 : ℂ) ^ 2 / 2)) +
        ((1 - a : ℝ) : ℂ) * (exp ((x2 : ℂ) * I) - (1 + (x2 : ℂ) * I - (x2 : ℂ) ^ 2 / 2)) := by
      simp only [hu, hy, hx1, hx2]
      push_cast
      ring_nf
      try simp only [Complex.I_sq]
      try ring
    have hb1 : ‖u i - ((1 - y i : ℝ) : ℂ)‖ ≤ |s| ^ 3 * Real.exp |t| := by
      rw [hkey]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ha0, abs_of_pos (by linarith : (0 : ℝ) < 1 - a)]
      have e1 := taylor_expI x1
      have e2 := taylor_expI x2
      have f1 : |x1| ^ 3 * Real.exp |x1| ≤ |s| ^ 3 * Real.exp |t| :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx1b 3)
          (Real.exp_le_exp.2 (hx1b.trans hs_le)) (by positivity) (by positivity)
      have f2 : |x2| ^ 3 * Real.exp |x2| ≤ |s| ^ 3 * Real.exp |t| :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx2b 3)
          (Real.exp_le_exp.2 (hx2b.trans hs_le)) (by positivity) (by positivity)
      have hA : 0 ≤ 1 - a := by linarith
      calc a * ‖exp ((x1 : ℂ) * I) - (1 + (x1 : ℂ) * I - (x1 : ℂ) ^ 2 / 2)‖ +
            (1 - a) * ‖exp ((x2 : ℂ) * I) - (1 + (x2 : ℂ) * I - (x2 : ℂ) ^ 2 / 2)‖
          ≤ a * (|s| ^ 3 * Real.exp |t|) + (1 - a) * (|s| ^ 3 * Real.exp |t|) := by
            gcongr
            · exact e1.trans f1
            · exact e2.trans f2
        _ = |s| ^ 3 * Real.exp |t| := by ring
    have hyb : y i ≤ s ^ 2 := by
      simp only [hy]
      have h1 : a * (1 - a) ≤ 1 := by nlinarith
      have h2 : c i ^ 2 ≤ 1 := by
        have := abs_le.1 hci
        nlinarith
      have h3 : 0 ≤ a * (1 - a) := mul_nonneg ha0.le (by linarith)
      have : s ^ 2 * (a * (1 - a)) * c i ^ 2 ≤ s ^ 2 * 1 * 1 := by
        gcongr
      nlinarith [sq_nonneg s]
    have hb2 : ‖((1 - y i : ℝ) : ℂ) - v i‖ ≤ |s| ^ 3 * (|t| * Real.exp (t ^ 2)) := by
      simp only [hv]
      refine (taylor_exp_neg (y i) (hy0 i)).trans ?_
      have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      have hy2 : y i ^ 2 ≤ |s| ^ 3 * |t| := by
        have h0 := hy0 i
        have : y i ^ 2 ≤ (|s| ^ 2) ^ 2 := by
          rw [← hs2]; exact pow_le_pow_left₀ h0 hyb 2
        have h4 : (|s| ^ 2) ^ 2 = |s| ^ 3 * |s| := by ring
        rw [h4] at this
        exact this.trans (by gcongr)
      have hye : Real.exp (y i) ≤ Real.exp (t ^ 2) := by
        apply Real.exp_le_exp.2
        refine hyb.trans ?_
        rw [hs2, ← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg _) hs_le 2
      calc y i ^ 2 * Real.exp (y i) ≤ (|s| ^ 3 * |t|) * Real.exp (t ^ 2) := by
            gcongr
        _ = _ := by ring
    calc ‖u i - v i‖ = ‖(u i - ((1 - y i : ℝ) : ℂ)) + (((1 - y i : ℝ) : ℂ) - v i)‖ := by
          congr 1; ring
      _ ≤ ‖u i - ((1 - y i : ℝ) : ℂ)‖ + ‖((1 - y i : ℝ) : ℂ) - v i‖ := norm_add_le _ _
      _ ≤ |s| ^ 3 * Real.exp |t| + |s| ^ 3 * (|t| * Real.exp (t ^ 2)) := add_le_add hb1 hb2
      _ = _ := by ring
  calc ∑ i, ‖u i - v i‖ ≤ ∑ _i : Fin N, |s| ^ 3 * (Real.exp |t| + |t| * Real.exp (t ^ 2)) :=
        Finset.sum_le_sum (fun i _ => hfac i)
    _ = N * (|s| ^ 3 * (Real.exp |t| + |t| * Real.exp (t ^ 2))) := by
        simp
    _ = |t| ^ 3 * (Real.exp |t| + |t| * Real.exp (t ^ 2)) / Real.sqrt N := by
        rw [hs, abs_div, abs_of_pos hsq, div_pow]
        have h3 : Real.sqrt N ^ 3 = N * Real.sqrt N := by
          rw [pow_succ, hsqsq]
        rw [h3]
        field_simp
