-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_B
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T02:14:04.647243+00:00
-- url     : https://prove2.me/submissions/dfda68b0-24e0-409d-bc11-0ebd89bdf8f3

import Definitions.hex_78.hex_5a.Def_MetricMinTest_geomMetric
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Definitions.hex_91.hex_5b.Def_MetricMinTest_Cna
import Definitions.hex_ed.hex_7e.Def_MetricMinTest_Bna
import Definitions.hex_9d.hex_36.Def_MetricMinTest_Bstar
import Definitions.hex_03.hex_99.Def_MetricMinTest_Supplement_Cstar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Theorems.hex_3e.hex_8d.Thm_MetricMinTest_proposition_4_1
import Theorems.hex_54.hex_64.Thm_MetricMinTest_Supplement_theorem_5_1

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_geom_telescopes (q : ℝ) (n : ℕ) :
    (1-q)*(∑ i ∈ Finset.range n,q^i) = 1-q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem phase_decay_sum_bounds (x : ℝ) (hx : 0 < x) (m : ℕ) :
    (1+min (m:ℝ) x⁻¹)/3 ≤ (∑ i ∈ Finset.range (m+1),(Real.exp (-x))^i) ∧
    (∑ i ∈ Finset.range (m+1),(Real.exp (-x))^i) ≤ 1+min (m:ℝ) x⁻¹ := by
  let q := Real.exp (-x)
  let n := m+1
  let S := ∑ i ∈ Finset.range n, q^i
  let y := min (m:ℝ) x⁻¹
  change (1+y)/3 ≤ S ∧ S ≤ 1+y
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgap : 0 < 1-q := sub_pos.mpr hq1
  have hn : 0 < (n:ℝ) := by dsimp [n]; positivity
  have hnE : (n:ℝ) = (m:ℝ)+1 := by simp [n]
  have hS0 : 1 ≤ S := by
    unfold S
    rw [← pow_zero q]
    exact Finset.single_le_sum (f := fun i : ℕ => q^i) (a := 0) (fun i _ => pow_nonneg hq.le _) (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  have hS1 : S ≤ (n:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range n, (1:ℝ) :=
        Finset.sum_le_sum (fun i _ => pow_le_one₀ hq.le hq1.le)
      _ = _ := by simp
  have H := phase_geom_telescopes q n
  change (1-q)*S = 1-q^n at H
  have hg1 : 1-q ≤ x := by
    have := Real.add_one_le_exp (-x)
    dsimp [q]; linarith
  have eg : 0 < 1+(n:ℝ)*x := by positivity
  have hSbound : (n:ℝ)/(1+(n:ℝ)*x) ≤ S := by
    have hQ : q^n ≤ (1+(n:ℝ)*x)⁻¹ := by
      rw [show q^n = (Real.exp ((n:ℝ)*x))⁻¹ by
        dsimp [q]; rw [← Real.exp_nat_mul,show (n:ℝ)*(-x) = -((n:ℝ)*x) by ring,Real.exp_neg]]
      exact (inv_le_inv₀ (Real.exp_pos _) eg).2 (by linarith [Real.add_one_le_exp ((n:ℝ)*x)])
    have F : (n:ℝ)*x/(1+(n:ℝ)*x) ≤ 1-q^n := by
      calc
        _ = 1-(1+(n:ℝ)*x)⁻¹ := by field_simp [eg.ne']; ring
        _ ≤ _ := sub_le_sub_left hQ _
    have G := (show (1-q)*S ≤ x*S from mul_le_mul_of_nonneg_right hg1 (by linarith))
    rw [H] at G
    have E := F.trans G
    apply le_of_mul_le_mul_left _ hx
    calc
      x*((n:ℝ)/(1+(n:ℝ)*x)) = (n:ℝ)*x/(1+(n:ℝ)*x) := by ring
      _ ≤ x*S := E
  have hSbound' : S ≤ 1+x⁻¹ := by
    have hQ : q ≤ (1+x)⁻¹ := by
      dsimp [q]; rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 (by linarith [Real.add_one_le_exp x])
    have hd : 0 < 1+x := by positivity
    have B : x/(1+x) ≤ 1-q := by
      calc
        _ = 1-(1+x)⁻¹ := by field_simp [hd.ne']; ring
        _ ≤ _ := sub_le_sub_left hQ _
    have E := mul_le_mul_of_nonneg_right B (by linarith [hS0] : 0 ≤ S)
    rw [H] at E
    have F : x/(1+x)*S ≤ 1 := E.trans (sub_le_self _ (pow_nonneg hq.le _))
    apply le_of_mul_le_mul_left _ (div_pos hx hd)
    calc
      _ ≤ 1 := F
      _ = (x/(1+x))*(1+x⁻¹) := by field_simp [hx.ne',hd.ne']; ring
  have hyN : y ≤ (n:ℝ) := (min_le_left _ _).trans (by rw [hnE]; linarith)
  have hyx : y*x ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_right (m:ℝ) x⁻¹) hx.le).trans_eq
    (inv_mul_cancel₀ hx.ne')
  have hy : y ≤ 2*((n:ℝ)/(1+(n:ℝ)*x)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ eg).mpr
    have E := mul_le_mul_of_nonneg_left hyx hn.le
    nlinarith only [E,hyN]
  constructor
  · have H := hy.trans (mul_le_mul_of_nonneg_left hSbound (by norm_num : (0:ℝ) ≤ 2))
    linarith only [H,hS0]
  · have A : S ≤ 1+(m:ℝ) := hS1.trans_eq (by rw [hnE]; ring)
    rw [add_min]
    exact le_min A hSbound'


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_min_rescale (m y z : ℝ) (hm : 0 ≤ m) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    min 1 z * (1+min m y) ≤ 1+min m (z*y) ∧
    1+min m (z*y) ≤ max 1 z * (1+min m y) := by
  let c := min 1 z
  let C := max 1 z
  have hc : 0 ≤ c := le_min (by norm_num) hz
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcz : c ≤ z := min_le_right _ _
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCz : z ≤ C := le_max_right _ _
  constructor
  · have H : c*min m y ≤ min m (z*y) := by
      apply le_min
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hc).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hm)
      · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hc).trans
          (mul_le_mul_of_nonneg_right hcz hy)
    simpa [mul_add,c] using add_le_add hc1 H
  · have H : min m (z*y) ≤ C*min m y := by
      by_cases h : m ≤ y
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 hm)
      · rw [min_eq_right (le_of_not_ge h)]
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hCz hy)
    simpa [mul_add,C] using add_le_add hC1 H

theorem phase_weighted_sum_bounds (q w : ℝ) (hq : 0 ≤ q) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (m : ℕ) :
    let S := ∑ i ∈ Finset.range (m+1),q^i
    let A := q^m + w*(∑ i ∈ Finset.range m,q^i)
    let B := 1 + w*(∑ i ∈ Finset.range m,q^(i+1))
    w*S ≤ A ∧ A ≤ S ∧ w*S ≤ B ∧ B ≤ S := by
  intro S A B
  have hA : S = (∑ i ∈ Finset.range m,q^i)+q^m := Finset.sum_range_succ _ _
  have hB : S = 1+∑ i ∈ Finset.range m,q^(i+1) := by
    unfold S
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hsum : 0 ≤ ∑ i ∈ Finset.range m,q^i := Finset.sum_nonneg fun i _ => pow_nonneg hq _
  have hsum' : 0 ≤ ∑ i ∈ Finset.range m,q^(i+1) := Finset.sum_nonneg fun i _ => pow_nonneg hq _
  have hqM : 0 ≤ q^m := pow_nonneg hq _
  refine ⟨?_,?_,?_,?_⟩
  · rw [hA]
    unfold A
    rw [mul_add]
    linarith only [mul_le_mul_of_nonneg_right hw₁ hqM]
  · rw [hA]
    unfold A
    linarith only [mul_le_mul_of_nonneg_right hw₁ hsum]
  · rw [hB]
    unfold B
    rw [mul_add,mul_one]
    linarith
  · rw [hB]
    unfold B
    linarith only [mul_le_mul_of_nonneg_right hw₁ hsum']

theorem phase_uniform_shape (b : ℝ) (hb : 2 ≤ b) (t : ℝ) (ht : 0 < t) (m : ℕ) :
    let q := Real.exp (-(Real.log b*t))
    let w := 1-b⁻¹
    let y := 1+min (m:ℝ) t⁻¹
    let c := (min 1 (Real.log b)⁻¹)/6
    let C := max 1 (Real.log b)⁻¹
    let A := q^m+w*(∑ i ∈ Finset.range m,q^i)
    let B := 1+w*(∑ i ∈ Finset.range m,q^(i+1))
    0 < c ∧ 0 < C ∧ c*y ≤ A ∧ A ≤ C*y ∧ c*y ≤ B ∧ B ≤ C*y := by
  intro q w y c C A B
  have hlog : 0 < Real.log b := Real.log_pos (by linarith)
  have hb₀ : 0 < b := by linarith
  have hw : (1/2:ℝ) ≤ w := by
    have H : b⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ hb₀ (by norm_num)).2 hb
    norm_num at H
    dsimp [w]; linarith
  have hw' : w ≤ 1 := by dsimp [w]; linarith [inv_nonneg.mpr hb₀.le]
  have hc : 0 < c := by dsimp [c]; exact div_pos (lt_min (by norm_num) (inv_pos.mpr hlog)) (by norm_num)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let S := ∑ i ∈ Finset.range (m+1),q^i
  obtain ⟨hS,hS'⟩ := phase_decay_sum_bounds (Real.log b*t) (mul_pos hlog ht) m
  have Eq : (Real.log b*t)⁻¹ = (Real.log b)⁻¹*t⁻¹ := by rw [mul_inv]
  rw [Eq] at hS hS'
  obtain ⟨hT,hT'⟩ := phase_min_rescale (m:ℝ) t⁻¹ (Real.log b)⁻¹
    (by positivity) (inv_nonneg.mpr ht.le) (inv_nonneg.mpr hlog.le)
  obtain ⟨hA,hA',hB,hB'⟩ := phase_weighted_sum_bounds q w (Real.exp_pos _).le (by linarith) hw' m
  have low : c*y ≤ w*S := by
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => pow_nonneg (Real.exp_pos _).le _
    calc
      _ = ((min 1 (Real.log b)⁻¹)*y)/6 := by dsimp [c]; ring
      _ ≤ (1+min (m:ℝ) ((Real.log b)⁻¹*t⁻¹))/6 := by
        exact div_le_div_of_nonneg_right hT (by norm_num)
      _ ≤ (1/2:ℝ)*S := by
        change (1+min (m:ℝ) ((Real.log b)⁻¹*t⁻¹))/6 ≤ (1/2)*(∑ i ∈ Finset.range (m+1),q^i)
        linarith only [hS]
      _ ≤ _ := mul_le_mul_of_nonneg_right hw hS0
  have high : S ≤ C*y := hS'.trans hT'
  exact ⟨hc,hC,low.trans hA,hA'.trans high,low.trans hB,hB'.trans high⟩


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_sum_forward {R : Type} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, f i) = ∑ i ∈ Finset.range m, f (i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega]
    rw [Finset.sum_insert (by simp),ih,Finset.sum_range_succ,add_comm]
  
theorem phase_sum_reverse {R : Type} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, f i) = ∑ i ∈ Finset.range m, f (m-i) := by
  rw [phase_sum_forward,← Finset.sum_range_reflect (fun i => f (i+1)) m]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  congr 1
  omega

noncomputable def phaseClosedRatio (b α : ℝ) (m : ℕ) : ℝ :=
  (if α < 1/2 then b^((2*α-1)*(m:ℝ)) else 1)*
    (1+(1-b⁻¹)*(∑ t ∈ Finset.Icc 1 m,b^((1-2*α)*(t:ℝ))))

theorem phase_closed_ratio_bounds (b : ℝ) (hb : 2 ≤ b) (α : ℝ) (m : ℕ) :
    let y := 1+(if α=1/2 then (m:ℝ) else min (m:ℝ) |1-2*α|⁻¹)
    let c := (min 1 (Real.log b)⁻¹)/6
    let C := max 1 (Real.log b)⁻¹
    0 < c ∧ 0 < C ∧ c*y ≤ phaseClosedRatio b α m ∧ phaseClosedRatio b α m ≤ C*y := by
  intro y c C
  have hb₀ : 0 < b := by linarith
  have hlog : 0 < Real.log b := Real.log_pos (by linarith)
  have hc : 0 < c := by dsimp [c]; exact div_pos (lt_min (by norm_num) (inv_pos.mpr hlog)) (by norm_num)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hw : (1/2:ℝ) ≤ 1-b⁻¹ := by
    have H : b⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ hb₀ (by norm_num)).2 hb
    norm_num at H; linarith
  refine ⟨hc,hC,?_⟩
  rcases lt_trichotomy α (1/2) with hα | rfl | hα
  · let t := 1-2*α
    have ht : 0 < t := by dsimp [t]; linarith
    let q := Real.exp (-(Real.log b*t))
    have Q (i : ℕ) : q^i = b^(-t*(i:ℝ)) := by
      dsimp [q]
      rw [← Real.exp_nat_mul,Real.rpow_def_of_pos hb₀]
      congr 1
      ring
    obtain ⟨_,_,hA,hA',_,_⟩ := phase_uniform_shape b hb t ht m
    have hy : y = 1+min (m:ℝ) t⁻¹ := by unfold y; rw [if_neg hα.ne,abs_of_pos ht]
    have hr : phaseClosedRatio b α m = q^m+(1-b⁻¹)*(∑ i ∈ Finset.range m,q^i) := by
      rw [phaseClosedRatio,if_pos hα,mul_add,mul_one]
      have F : b^((2*α-1)*(m:ℝ)) = q^m := by rw [Q]; unfold t; congr 1; ring
      rw [mul_left_comm,F,Finset.mul_sum,phase_sum_reverse (fun i => q^m*b^((1-2*α)*(i:ℝ))) m]
      congr 2
      apply Finset.sum_congr rfl
      intro i hi
      have h := (Finset.mem_range.1 hi).le
      rw [Q,Q,← Real.rpow_add hb₀,Nat.cast_sub h]
      congr 1
      unfold t
      ring
    rw [hr,hy]
    exact ⟨hA,hA'⟩
  · have A : phaseClosedRatio b (1/2) m = 1+(1-b⁻¹)*(m:ℝ) := by
      unfold phaseClosedRatio
      simp [phase_sum_forward]
    have hy : y = 1+(m:ℝ) := by simp [y]
    rw [A,hy]
    constructor
    · have hcl : c ≤ 1/2 := by
        have h := min_le_left (1:ℝ) (Real.log b)⁻¹
        dsimp [c]; linarith
      have J := mul_le_mul_of_nonneg_right hcl (show 0 ≤ (1:ℝ)+(m:ℝ) by positivity)
      have K := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg m)
      linarith only [J,K]
    · have hw' : 1-b⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr hb₀.le]
      have HC : 1 ≤ C := le_max_left _ _
      have J := mul_le_mul_of_nonneg_right HC (show 0 ≤ (1:ℝ)+(m:ℝ) by positivity)
      have K := mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg m)
      linarith only [J,K]
  · let t := 2*α-1
    have ht : 0 < t := by dsimp [t]; linarith
    let q := Real.exp (-(Real.log b*t))
    have Q (i : ℕ) : q^i = b^(-t*(i:ℝ)) := by
      dsimp [q]
      rw [← Real.exp_nat_mul,Real.rpow_def_of_pos hb₀]
      congr 1
      ring
    obtain ⟨_,_,_,_,hB,hB'⟩ := phase_uniform_shape b hb t ht m
    have hy : y = 1+min (m:ℝ) t⁻¹ := by
      unfold y
      rw [if_neg hα.ne',abs_of_neg (by linarith : 1-2*α<0)]
      congr 2
      unfold t; ring
    have hr : phaseClosedRatio b α m = 1+(1-b⁻¹)*(∑ i ∈ Finset.range m,q^(i+1)) := by
      rw [phaseClosedRatio,if_neg (not_lt_of_ge hα.le),one_mul,phase_sum_forward]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      rw [Q]
      congr 1
      unfold t
      ring
    rw [hr,hy]
    exact ⟨hB,hB'⟩


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement

theorem phase_workload_ratio_eq (b α γ H F : ℝ) (hb : 2 ≤ b) (hγ : 0 < γ) (m : ℕ)
    (hH : H = b^m/(γ^2*(1+(1-b⁻¹)*(∑ t ∈ Finset.Icc 1 m,b^((1-2*α)*(t:ℝ))))))
    (hF : F = if α < 1/2 then (γ^2)⁻¹*(b^m)^(2*α) else (γ^2)⁻¹*b^m) :
    F/H = phaseClosedRatio b α m := by
  let D := 1+(1-b⁻¹)*(∑ t ∈ Finset.Icc 1 m,b^((1-2*α)*(t:ℝ)))
  have hb₀ : 0 < b := by linarith
  have hw : 0 ≤ 1-b⁻¹ := by
    have := (inv_le_inv₀ hb₀ (by norm_num : (0:ℝ) < 1)).2 (show 1 ≤ b by linarith)
    norm_num at this
    linarith
  have hD : 0 < D := by
    unfold D
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hw (Finset.sum_nonneg fun t _ => Real.rpow_nonneg hb₀.le _))
  have hk : 0 < b^m := pow_pos hb₀ _
  have hH' : H = b^m/(γ^2*D) := hH
  unfold phaseClosedRatio
  change F/H = (if α<1/2 then _ else 1)*D
  rw [hH',hF]
  split
  · have E : (b^m)^(2*α)/(b^m) = b^((2*α-1)*(m:ℝ)) := by
      rw [← Real.rpow_natCast b m,← Real.rpow_mul hb₀.le,← Real.rpow_sub hb₀]
      congr 1
      ring
    rw [← E]
    field_simp [hk.ne',hD.ne',hγ.ne']
  · field_simp [hk.ne',hD.ne',hγ.ne']

theorem phase_workload_ratio_bounds_of_formulas (b α γ H F : ℝ)
    (hb : 2 ≤ b) (hγ : 0 < γ) (m : ℕ)
    (hH : H = b^m/(γ^2*(1+(1-b⁻¹)*(∑ t ∈ Finset.Icc 1 m,b^((1-2*α)*(t:ℝ))))))
    (hF : F = if α < 1/2 then (γ^2)⁻¹*(b^m)^(2*α) else (γ^2)⁻¹*b^m) :
    let y := 1+(if α=1/2 then (m:ℝ) else min (m:ℝ) |1-2*α|⁻¹)
    let c := (min 1 (Real.log b)⁻¹)/6
    let C := max 1 (Real.log b)⁻¹
    0 < c ∧ 0 < C ∧ c*y ≤ F/H ∧ F/H ≤ C*y := by
  rw [phase_workload_ratio_eq b α γ H F hb hγ m hH hF]
  exact phase_closed_ratio_bounds b hb α m


end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement
open MetricMinTest

theorem phase_geom_isGapProfile (b m : ℕ) (hb : 2 ≤ b) (α γ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) : IsGapProfile m γ (geomProfile b α γ) := by
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  refine ⟨by simp [geomProfile],?_,?_⟩
  · intro t ht
    unfold geomProfile
    apply mul_le_mul_of_nonneg_left _ hγ.le
    apply Real.rpow_le_rpow_of_exponent_le hb₁
    push_cast
    linarith
  · unfold geomProfile
    exact mul_nonneg hγ.le (Real.rpow_nonneg (by positivity) _)

theorem phase_geom_square (b : ℕ) (α γ : ℝ) (t : ℕ) :
    (geomProfile b α γ t)^2 = γ^2 * (b:ℝ)^(-(2*α)*(t:ℝ)) := by
  unfold geomProfile
  rw [mul_pow,← Real.rpow_natCast ((b:ℝ)^(-(α*(t:ℝ)))) 2,← Real.rpow_mul (by positivity)]
  congr 2
  push_cast
  ring

theorem phase_geom_kappa (b m : ℕ) (hb : 2 ≤ b) (α γ : ℝ) :
    kappa b m (geomProfile b α γ) =
      γ^2 * (1+(1-(b:ℝ)⁻¹)*(∑ t ∈ Finset.Icc 1 m,(b:ℝ)^((1-2*α)*(t:ℝ)))) := by
  have hb₀ : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have terms (t : ℕ) (ht : 0 < t) :
      levCount b t * (geomProfile b α γ t)^2 =
        γ^2*(1-(b:ℝ)⁻¹)*(b:ℝ)^((1-2*α)*(t:ℝ)) := by
    have B : (b:ℝ)^(t-1) = ((b:ℝ)^t)*(b:ℝ)⁻¹ := by
      conv_rhs => rw [show t = (t-1)+1 by omega,pow_succ]
      field_simp [hb₀.ne']
    rw [levCount,if_neg ht.ne',B,phase_geom_square]
    have K : (b:ℝ)^t*(b:ℝ)^(-(2*α)*(t:ℝ)) = (b:ℝ)^((1-2*α)*(t:ℝ)) := by
      rw [← Real.rpow_natCast b t,← Real.rpow_add hb₀]
      congr 1
      ring
    rw [← K]
    ring
  have E : (∑ i ∈ Finset.range m, levCount b (i+1)*(geomProfile b α γ (i+1))^2) =
      ∑ i ∈ Finset.range m, γ^2*(1-(b:ℝ)⁻¹)*(b:ℝ)^((1-2*α)*((i+1:ℕ):ℝ)) :=
    Finset.sum_congr rfl fun i _ => terms (i+1) (by omega)
  rw [kappa,Finset.sum_range_succ',E,← Finset.mul_sum,phase_sum_forward]
  rw [show levCount b 0*(geomProfile b α γ 0)^2 = γ^2 by simp [levCount,geomProfile]]
  ring

theorem phase_geom_cert_formula (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (α γ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) :
    certWorkload (geomMetric b m α γ) γ =
      (if α<1/2 then (γ^2)⁻¹*((b:ℝ)^m)^(2*α) else (γ^2)⁻¹*(b:ℝ)^m) := by
  classical
  have hb₀ : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  let g := geomProfile b α γ
  have hg (t : ℕ) : 0 < g t := mul_pos hγ (Real.rpow_pos_of_pos hb₀ _)
  let π (t : {t : ℕ // t ≤ m ∧ 0 < g t}) := 1/((b:ℝ)^(t:ℕ)*g t^2)
  have P (t : {t : ℕ // t ≤ m ∧ 0 < g t}) : π t = (γ^2)⁻¹*(b:ℝ)^((2*α-1)*(t:ℕ)) := by
    unfold π g
    rw [phase_geom_square,← Real.rpow_natCast b (t:ℕ)]
    have E : (b:ℝ)^((t:ℕ):ℝ)*(γ^2*(b:ℝ)^(-(2*α)*(t:ℕ))) =
        γ^2*(b:ℝ)^(-((2*α-1)*(t:ℕ))) := by
      rw [mul_left_comm,← Real.rpow_add hb₀]
      congr 2
      ring
    rw [E,Real.rpow_neg hb₀.le,one_div,mul_inv,inv_inv]
  change certWorkload (gapMetric b m g) γ = _
  rw [(proposition_4_1 b m hb hm γ hγ g (phase_geom_isGapProfile b m hb α γ hα hγ)).2]
  change (b:ℝ)^m*(⨅ t,π t) = _
  let a : {t : ℕ // t ≤ m ∧ 0 < g t} :=
    if hs : α<1/2 then ⟨m,le_rfl,hg m⟩ else ⟨0,Nat.zero_le _,hg 0⟩
  letI : Nonempty {t : ℕ // t ≤ m ∧ 0 < g t} := ⟨a⟩
  have hmin (s : {t : ℕ // t ≤ m ∧ 0 < g t}) : π a ≤ π s := by
    rw [P,P]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
    apply Real.rpow_le_rpow_of_exponent_le hb₁
    by_cases H : α<1/2
    · have hsm : (s:ℕ) ≤ m := s.2.1
      have hsm' : ((s:ℕ):ℝ) ≤ m := by exact_mod_cast hsm
      have he : 2*α-1 ≤ 0 := by linarith
      simpa only [a,dif_pos H] using mul_le_mul_of_nonpos_left hsm' he
    · have he : 0 ≤ 2*α-1 := by linarith [le_of_not_gt H]
      simpa only [a,dif_neg H,Nat.cast_zero,mul_zero] using
        mul_nonneg he (show 0 ≤ ((s:ℕ):ℝ) from Nat.cast_nonneg _)
  have hbd : BddBelow (Set.range π) := ⟨π a,by rintro _ ⟨s,rfl⟩; exact hmin s⟩
  have HE : (⨅ s,π s) = π a := le_antisymm (ciInf_le hbd a) (le_ciInf hmin)
  rw [HE,P]
  by_cases H : α<1/2
  · simp only [if_pos H,a,dif_pos H]
    rw [← Real.rpow_natCast b m,← Real.rpow_mul hb₀.le,mul_left_comm,← Real.rpow_add hb₀]
    congr 2
    ring
  · simp only [if_neg H,a,dif_neg H,Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one]
    ring

theorem phase_geom_info_formula (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (α γ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) :
    infoWorkload (geomMetric b m α γ) γ = (b:ℝ)^m/
      (γ^2*(1+(1-(b:ℝ)⁻¹)*(∑ t ∈ Finset.Icc 1 m,(b:ℝ)^((1-2*α)*(t:ℝ))))) := by
  unfold geomMetric
  rw [(proposition_4_1 b m hb hm γ hγ _ (phase_geom_isGapProfile b m hb α γ hα hγ)).1,
    phase_geom_kappa b m hb α γ]

theorem phase_geom_uniform_ratio (b : ℕ) (hb : 2 ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ α : ℝ, 0 < α → ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0:ℝ) (1/4) →
        c*(1+(if α=1/2 then (m:ℝ) else min (m:ℝ) |1-2*α|⁻¹)) ≤
          certWorkload (geomMetric b m α γ) γ / infoWorkload (geomMetric b m α γ) γ ∧
        certWorkload (geomMetric b m α γ) γ / infoWorkload (geomMetric b m α γ) γ ≤
          C*(1+(if α=1/2 then (m:ℝ) else min (m:ℝ) |1-2*α|⁻¹)) := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hl : 0 < Real.log (b:ℝ) := Real.log_pos (by linarith)
  refine ⟨min 1 (Real.log (b:ℝ))⁻¹/6,max 1 (Real.log (b:ℝ))⁻¹,
    div_pos (lt_min zero_lt_one (inv_pos.mpr hl)) (by norm_num),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro α hα m hm γ hγ
  exact (phase_workload_ratio_bounds_of_formulas (b:ℝ) α γ _ _ hb' hγ.1 m
    (phase_geom_info_formula b m hb hm α γ hα hγ.1)
    (phase_geom_cert_formula b m hb hm α γ hα hγ.1)).2.2




end MetricMinTest.Supplement

end

section

open scoped BigOperators
namespace MetricMinTest.Supplement
open MetricMinTest

theorem phase_geom_info_pos (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (α γ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) :
    0 < infoWorkload (geomMetric b m α γ) γ := by
  have hb₀ : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hw : 0 ≤ 1-(b:ℝ)⁻¹ := by
    have H := (inv_le_inv₀ hb₀ (by norm_num : (0:ℝ) < 1)).2 (show (1:ℝ) ≤ b by
      exact_mod_cast (show 1 ≤ b by omega))
    norm_num at H
    linarith
  rw [phase_geom_info_formula b m hb hm α γ hα hγ]
  exact div_pos (pow_pos hb₀ _) (mul_pos (sq_pos_of_pos hγ) (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hw (Finset.sum_nonneg fun i _ => Real.rpow_nonneg hb₀.le _))))

theorem phase_offcritical_workloads (b : ℕ) (hb : 2 ≤ b) (α : ℝ)
    (hα : 0 < α) (hne : α ≠ 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0:ℝ) (1/4) →
        c * infoWorkload (geomMetric b m α γ) γ ≤ certWorkload (geomMetric b m α γ) γ ∧
        certWorkload (geomMetric b m α γ) γ ≤ C*infoWorkload (geomMetric b m α γ) γ := by
  obtain ⟨c,C,hc,hC,H⟩ := phase_geom_uniform_ratio b hb
  let R := 1+|1-2*α|⁻¹
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.mpr (abs_nonneg _))
  refine ⟨c,C*R,hc,mul_pos hC hR,?_⟩
  intro m hm γ hγ
  have hP := phase_geom_info_pos b m hb hm α γ hα hγ.1
  obtain ⟨hl,hu⟩ := H α hα m hm γ hγ
  rw [if_neg hne] at hl hu
  constructor
  · apply (le_div_iff₀ hP).mp
    have h := mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ 1+min (m:ℝ) |1-2*α|⁻¹ from
        le_add_of_nonneg_right (le_min (Nat.cast_nonneg _) (inv_nonneg.mpr (abs_nonneg _)))) hc.le
    exact (by simpa only [mul_one] using h : c ≤ _).trans hl
  · apply (div_le_iff₀ hP).mp
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    change 1+min (m:ℝ) |1-2*α|⁻¹ ≤ 1+|1-2*α|⁻¹
    linarith [min_le_right (m:ℝ) |1-2*α|⁻¹]


end MetricMinTest.Supplement

end

section

open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem phase_B_of_main_bounds_recovered
  (hmain :
(∀ b : ℕ, 2 ≤ b → ∀ α : ℝ, 0 < α → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) → δ ∈ Set.Ioc (0 : ℝ) (1 / 10) →
        (α < 1 / 2 →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) * Real.log (1 / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) * Real.log (1 / δ)))) ∧
        (α = 1 / 2 →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m +
              infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m +
              infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ)))) ∧
        (1 / 2 < α →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m * Real.log ((b : ℝ) ^ m / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m * Real.log ((b : ℝ) ^ m / δ)))) ∧
        infoWorkload (geomMetric b m α γ) γ = (b : ℝ) ^ m /
          (γ ^ 2 * (1 + (1 - 1 / (b : ℝ)) *
            ∑ t ∈ Finset.Icc 1 m, (b : ℝ) ^ ((1 - 2 * α) * (t : ℝ)))) ∧
        certWorkload (geomMetric b m α γ) γ =
          (if α < 1 / 2 then (γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) else (γ ^ 2)⁻¹ * (b : ℝ) ^ m) ∧
        (α ≠ 1 / 2 →
          ENNReal.ofReal (c * (infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))) ≤
            Cstar (geomMetric b m α γ) γ δ ∧
          Cstar (geomMetric b m α γ) γ δ ≤ Bstar (geomMetric b m α γ) γ δ ∧
          Bstar (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * (infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ)))))) :
(∀ b : ℕ, 2 ≤ b → ∀ α : ℝ, 0 < α → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) → δ ∈ Set.Ioc (0 : ℝ) (1 / 10) →
        (α < 1 / 2 →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) * Real.log (1 / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) * Real.log (1 / δ)))) ∧
        (α = 1 / 2 →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m +
              infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m +
              infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ)))) ∧
        (1 / 2 < α →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m * Real.log ((b : ℝ) ^ m / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m * Real.log ((b : ℝ) ^ m / δ)))) ∧
        (α ≠ 1 / 2 →
          c * infoWorkload (geomMetric b m α γ) γ ≤ certWorkload (geomMetric b m α γ) γ ∧
          certWorkload (geomMetric b m α γ) γ ≤ C * infoWorkload (geomMetric b m α γ) γ ∧
          ENNReal.ofReal (c * (infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))) ≤
            Cstar (geomMetric b m α γ) γ δ ∧
          Cstar (geomMetric b m α γ) γ δ ≤ Bstar (geomMetric b m α γ) γ δ ∧
          Bstar (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * (infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))))) ∧
    (∀ b : ℕ, 2 ≤ b → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ α : ℝ, 0 < α → ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        c * (1 + (if α = 1 / 2 then (m : ℝ) else min (m : ℝ) |1 - 2 * α|⁻¹)) ≤
          certWorkload (geomMetric b m α γ) γ / infoWorkload (geomMetric b m α γ) γ ∧
        certWorkload (geomMetric b m α γ) γ / infoWorkload (geomMetric b m α γ) γ ≤
          C * (1 + (if α = 1 / 2 then (m : ℝ) else min (m : ℝ) |1 - 2 * α|⁻¹))) := by
  refine ⟨?_, phase_geom_uniform_ratio⟩
  intro b hb α hα
  obtain ⟨c,C,hc,hC,H⟩ := hmain b hb α hα
  have extras : ∃ p Q : ℝ, 0 < p ∧ 0 < Q ∧
      ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0:ℝ) (1/4) →
        α ≠ 1/2 →
        p * infoWorkload (geomMetric b m α γ) γ ≤ certWorkload (geomMetric b m α γ) γ ∧
        certWorkload (geomMetric b m α γ) γ ≤ Q * infoWorkload (geomMetric b m α γ) γ := by
    by_cases h : α = 1/2
    · exact ⟨1,1,zero_lt_one,zero_lt_one,fun _ _ _ _ hn => (hn h).elim⟩
    · obtain ⟨p,Q,hp,hQ,Hoff⟩ := phase_offcritical_workloads b hb α hα h
      exact ⟨p,Q,hp,hQ,fun m hm γ hγ _ => Hoff m hm γ hγ⟩
  obtain ⟨p,Q,hp,hQ,Hoff⟩ := extras
  refine ⟨min c p,max C Q,lt_min hc hp,hC.trans_le (le_max_left _ _),?_⟩
  intro m hm γ δ hγ hδ
  let d := geomMetric b m α γ
  have hb₀ : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hk : (1:ℝ) ≤ (b:ℝ)^m := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hL : 0 ≤ Real.log (1/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hK : 0 ≤ Real.log ((b:ℝ)^m/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hi : 0 ≤ infoWorkload d γ := (phase_geom_info_pos b m hb hm α γ hα hγ.1).le
  have weaken (x : ℝ) (hx : 0 ≤ x) (A B : ℝ≥0∞)
      (h : ENNReal.ofReal (c*x) ≤ A ∧ A ≤ B ∧ B ≤ ENNReal.ofReal (C*x)) :
      ENNReal.ofReal (min c p*x) ≤ A ∧ A ≤ B ∧ B ≤ ENNReal.ofReal (max C Q*x) :=
    ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hx)).trans h.1,
      h.2.1,h.2.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))⟩
  obtain ⟨S,T,V,_,_,HA⟩ := H m hm γ δ hγ hδ
  refine ⟨fun h => weaken _ (by positivity) _ _ (S h),
    fun h => weaken _ (by positivity) _ _ (T h),
    fun h => weaken _ (by positivity) _ _ (V h),?_⟩
  intro h
  obtain ⟨hlo,hup⟩ := Hoff m hm γ hγ h
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hi).trans hlo,
    hup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hi),
    weaken _ (mul_nonneg hi hL) _ _ (HA h)⟩


end MetricMinTest.Supplement

end

section

open MetricMinTest MetricMinTest.Supplement
open scoped ENNReal BigOperators
theorem solution :
    (∀ b : ℕ, 2 ≤ b → ∀ α : ℝ, 0 < α → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) → δ ∈ Set.Ioc (0 : ℝ) (1 / 10) →
        (α < 1 / 2 →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) * Real.log (1 / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * ((b : ℝ) ^ m) ^ (2 * α) * Real.log (1 / δ)))) ∧
        (α = 1 / 2 →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m +
              infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m +
              infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ)))) ∧
        (1 / 2 < α →
          ENNReal.ofReal (c * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m * Real.log ((b : ℝ) ^ m / δ))) ≤
            Cna (geomMetric b m α γ) γ δ ∧
          Cna (geomMetric b m α γ) γ δ ≤ Bna (geomMetric b m α γ) γ δ ∧
          Bna (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * ((γ ^ 2)⁻¹ * (b : ℝ) ^ m * Real.log ((b : ℝ) ^ m / δ)))) ∧
        (α ≠ 1 / 2 →
          c * infoWorkload (geomMetric b m α γ) γ ≤ certWorkload (geomMetric b m α γ) γ ∧
          certWorkload (geomMetric b m α γ) γ ≤ C * infoWorkload (geomMetric b m α γ) γ ∧
          ENNReal.ofReal (c * (infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))) ≤
            Cstar (geomMetric b m α γ) γ δ ∧
          Cstar (geomMetric b m α γ) γ δ ≤ Bstar (geomMetric b m α γ) γ δ ∧
          Bstar (geomMetric b m α γ) γ δ ≤
            ENNReal.ofReal (C * (infoWorkload (geomMetric b m α γ) γ * Real.log (1 / δ))))) ∧
    (∀ b : ℕ, 2 ≤ b → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ α : ℝ, 0 < α → ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        c * (1 + (if α = 1 / 2 then (m : ℝ) else min (m : ℝ) |1 - 2 * α|⁻¹)) ≤
          certWorkload (geomMetric b m α γ) γ / infoWorkload (geomMetric b m α γ) γ ∧
        certWorkload (geomMetric b m α γ) γ / infoWorkload (geomMetric b m α γ) γ ≤
          C * (1 + (if α = 1 / 2 then (m : ℝ) else min (m : ℝ) |1 - 2 * α|⁻¹))) := by
  exact phase_B_of_main_bounds_recovered theorem_5_1.1

end

#print axioms solution
