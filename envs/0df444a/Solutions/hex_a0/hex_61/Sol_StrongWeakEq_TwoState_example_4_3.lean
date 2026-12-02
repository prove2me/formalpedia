-- Prove2me | solution 1 for StrongWeakEq.TwoState.example_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:39:03.08291+00:00
-- url     : https://prove2.me/submissions/e3b73313-cc02-414a-9dc4-d0e99bc53d04

import Mathlib
import Definitions.hex_d2.hex_09.Def_StrongWeakEq_Existence_Model
import Definitions.hex_ac.hex_2f.Def_StrongWeakEq_Existence_SecondOrder
import Definitions.hex_7a.hex_0b.Def_StrongWeakEq_TwoState_TwoStateModel
import Definitions.hex_de.hex_68.Def_StrongWeakEq_TwoState_Example43

open Matrix MeasureTheory Filter Topology

namespace Ex43Aux
open StrongWeakEq.TwoState StrongWeakEq.Existence

lemma exp_gen (a b t : ℝ) (hs : 0 < a + b) :
    NormedSpace.exp (t • gen a b) =
      !![(b + a * Real.exp (-(a + b) * t)) / (a + b), (a - a * Real.exp (-(a + b) * t)) / (a + b);
         (b - b * Real.exp (-(a + b) * t)) / (a + b), (a + b * Real.exp (-(a + b) * t)) / (a + b)] := by
  have hs' : a + b ≠ 0 := hs.ne'
  set U : Matrix (Fin 2) (Fin 2) ℝ := !![1, a; 1, -b] with hU
  set V : Matrix (Fin 2) (Fin 2) ℝ := !![b / (a + b), a / (a + b); 1 / (a + b), -1 / (a + b)] with hV
  have hUV : U * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hU, hV, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have hinv : U⁻¹ = V := Matrix.inv_eq_right_inv hUV
  have hunit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr
    (Matrix.isUnit_det_of_right_inverse hUV)
  have hdecomp : t • gen a b = U * diagonal ![0, -(a + b) * t] * U⁻¹ := by
    rw [hinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hU, hV, gen, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal] <;> field_simp <;> ring
  rw [hdecomp, Matrix.exp_conj U _ hunit, Matrix.exp_diagonal, Pi.exp_def, hinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hU, hV, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal, ← Real.exp_eq_exp_ℝ] <;> field_simp <;> ring

lemma exp_gen_c (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ c : ℝ → ℝ, Continuous c ∧ c 0 = 0 ∧ HasDerivAt c 1 0 ∧
      ∀ t, NormedSpace.exp (t • gen a b) = 1 + c t • gen a b := by
  rcases (eq_or_lt_of_le (add_nonneg ha hb)) with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    have hg : gen 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gen]
    refine ⟨id, continuous_id, rfl, hasDerivAt_id 0, fun t => ?_⟩
    simp [hg]
  · refine ⟨fun t => (1 - Real.exp (-(a+b) * t)) / (a+b), ?_, ?_, ?_, fun t => ?_⟩
    · fun_prop
    · simp
    · have := ((((hasDerivAt_id' (0:ℝ)).const_mul (-(a+b))).exp).const_sub 1).div_const (a+b)
      refine this.congr_deriv ?_
      simp [h.ne']
    · rw [exp_gen a b t h]
      ext i j; fin_cases i <;> fin_cases j <;> simp [gen] <;> field_simp <;> ring

lemma expQs (s : ℝ) : NormedSpace.exp (s • Qstar) =
    !![7/12 + 5/12 * Real.exp (-s), 5/12 - 5/12 * Real.exp (-s);
       7/12 - 7/12 * Real.exp (-s), 5/12 + 7/12 * Real.exp (-s)] := by
  rw [Qstar, exp_gen _ _ s (by norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num


noncomputable def dd (k : Fin 2) : ℝ := if k = 0 then -5/6 else 7/6

noncomputable def V (k : Fin 2) (ε : ℝ) : ℝ :=
  (95/288 + dd k / 4) * Real.exp (-1 * ε) + (95/576 + dd k / 6) * Real.exp (-2 * ε)

lemma intIoi (ε α β γ : ℝ) :
    IntegrableOn (fun t => α * Real.exp (-1 * t) + β * Real.exp (-2 * t) + γ * Real.exp (-3 * t))
      (Set.Ioi ε) ∧
    ∫ t in Set.Ioi ε, (α * Real.exp (-1 * t) + β * Real.exp (-2 * t) + γ * Real.exp (-3 * t)) =
      α * Real.exp (-1 * ε) + β * Real.exp (-2 * ε) / 2 + γ * Real.exp (-3 * ε) / 3 := by
  have i1 := integrableOn_exp_mul_Ioi (a := -1) (by norm_num) ε
  have i2 := integrableOn_exp_mul_Ioi (a := -2) (by norm_num) ε
  have i3 := integrableOn_exp_mul_Ioi (a := -3) (by norm_num) ε
  refine ⟨((i1.const_mul α).add (i2.const_mul β)).add (i3.const_mul γ), ?_⟩
  have e1 : ∫ t in Set.Ioi ε, (α * Real.exp (-1 * t) + β * Real.exp (-2 * t) + γ * Real.exp (-3 * t))
      = (∫ t in Set.Ioi ε, (α * Real.exp (-1 * t) + β * Real.exp (-2 * t)))
        + ∫ t in Set.Ioi ε, γ * Real.exp (-3 * t) :=
    integral_add ((i1.const_mul α).add (i2.const_mul β)) (i3.const_mul γ)
  have e2 : ∫ t in Set.Ioi ε, (α * Real.exp (-1 * t) + β * Real.exp (-2 * t))
      = (∫ t in Set.Ioi ε, α * Real.exp (-1 * t)) + ∫ t in Set.Ioi ε, β * Real.exp (-2 * t) :=
    integral_add (i1.const_mul α) (i2.const_mul β)
  rw [e1, e2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_exp_mul_Ioi (by norm_num), integral_exp_mul_Ioi (by norm_num),
      integral_exp_mul_Ioi (by norm_num)]
  ring

lemma tail_pt (k : Fin 2) (ε t : ℝ) :
    ∑ j, NormedSpace.exp ((t - ε) • Qstar) k j * ex43 t j (Qstar j) =
      95/288 * Real.exp (-1 * t) + (95/288 + dd k * Real.exp ε / 2) * Real.exp (-2 * t)
        + (dd k * Real.exp ε / 2) * Real.exp (-3 * t) := by
  have h1 : Real.exp (-(t - ε)) = Real.exp ε * Real.exp (-1 * t) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-2 * t) = Real.exp (-1 * t) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp (-3 * t) = Real.exp (-1 * t) ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [expQs, h1, h2, h3]
  simp only [ex43, twoStatePayoff, discount, Qstar, gen, h2]
  fin_cases k <;> simp [Fin.sum_univ_two, ex43g₁, ex43g₂, dd] <;> ring


lemma tail (k : Fin 2) (ε : ℝ) :
    IntegrableOn (fun t => ∑ j, NormedSpace.exp ((t - ε) • Qstar) k j * ex43 t j (Qstar j))
      (Set.Ioi ε) ∧
    ∫ t in Set.Ioi ε, ∑ j, NormedSpace.exp ((t - ε) • Qstar) k j * ex43 t j (Qstar j) = V k ε := by
  have hf : (fun t => ∑ j, NormedSpace.exp ((t - ε) • Qstar) k j * ex43 t j (Qstar j)) = fun t =>
      95/288 * Real.exp (-1 * t) + (95/288 + dd k * Real.exp ε / 2) * Real.exp (-2 * t)
        + (dd k * Real.exp ε / 2) * Real.exp (-3 * t) := funext (tail_pt k ε)
  obtain ⟨hi, hv⟩ := intIoi ε (95/288) (95/288 + dd k * Real.exp ε / 2) (dd k * Real.exp ε / 2)
  refine ⟨hf ▸ hi, ?_⟩
  rw [hf, hv, V]
  have h2 : Real.exp (-2 * ε) = Real.exp (-1 * ε) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp (-3 * ε) = Real.exp (-1 * ε) ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
  have h4 : Real.exp ε * Real.exp (-1 * ε) = 1 := by rw [← Real.exp_add]; simp
  rw [h2, h3]
  linear_combination (dd k * Real.exp (-1 * ε) / 4 + dd k * Real.exp (-1 * ε) ^ 2 / 6) * h4

lemma payoff_eq (k : Fin 2) : payoff ex43 Qstar k = V k 0 := by
  have := (tail k 0).2
  simp only [sub_zero] at this
  exact this

lemma concat_eq (Q : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    (hQc : Continuous fun t : ℝ => ∑ j, NormedSpace.exp (t • Q) i j * ex43 t j (Q j))
    (ε : ℝ) (hε : 0 < ε) :
    concatPayoff ex43 ε Q Qstar i =
      (∫ t in (0:ℝ)..ε, ∑ j, NormedSpace.exp (t • Q) i j * ex43 t j (Q j)) +
      ∑ k, NormedSpace.exp (ε • Q) i k * V k ε := by
  unfold concatPayoff
  have eq1 : Set.EqOn
      (fun t => ∑ j, concatTrans ε Q Qstar t i j * ex43 t j (if t ≤ ε then Q j else Qstar j))
      (fun t : ℝ => ∑ j, NormedSpace.exp (t • Q) i j * ex43 t j (Q j)) (Set.Ioc 0 ε) := by
    intro t ht; simp [concatTrans, ht.2]
  have eq2 : Set.EqOn
      (fun t => ∑ j, concatTrans ε Q Qstar t i j * ex43 t j (if t ≤ ε then Q j else Qstar j))
      (fun t => NormedSpace.exp (ε • Q) i 0 *
          (∑ j, NormedSpace.exp ((t - ε) • Qstar) 0 j * ex43 t j (Qstar j))
        + NormedSpace.exp (ε • Q) i 1 *
          (∑ j, NormedSpace.exp ((t - ε) • Qstar) 1 j * ex43 t j (Qstar j))) (Set.Ioi ε) := by
    intro t ht
    have : ¬ t ≤ ε := not_le.mpr ht
    simp only [concatTrans, this, if_false, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have i1 := ((hQc.integrableOn_Icc (μ := volume) (a := 0) (b := ε)).mono_set Set.Ioc_subset_Icc_self).congr_fun
    eq1.symm measurableSet_Ioc
  have j0 := (tail 0 ε).1.const_mul (NormedSpace.exp (ε • Q) i 0)
  have j1 := (tail 1 ε).1.const_mul (NormedSpace.exp (ε • Q) i 1)
  have i2 := IntegrableOn.congr_fun (j0.add j1) eq2.symm measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi hε.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi i1 i2, setIntegral_congr_fun measurableSet_Ioc eq1,
    setIntegral_congr_fun measurableSet_Ioi eq2, intervalIntegral.integral_of_le hε.le,
    integral_add j0 j1, integral_const_mul, integral_const_mul, (tail 0 ε).2, (tail 1 ε).2,
    Fin.sum_univ_two]

lemma not_strong_pt (ε : ℝ) (hε : 0 < ε) :
    payoff ex43 Qstar 1 < concatPayoff ex43 ε (gen (5/12) 0) Qstar 1 := by
  have hrow : ∀ (t : ℝ) (j : Fin 2), NormedSpace.exp (t • gen (5/12) 0) 1 j = if j = 0 then 0 else 1 := by
    intro t j; rw [exp_gen _ _ t (by norm_num)]; fin_cases j <;> simp
  have hh : (fun t : ℝ => ∑ j, NormedSpace.exp (t • gen (5/12) 0) 1 j * ex43 t j (gen (5/12) 0 j))
      = fun t => 193/144 * (1/2 * Real.exp (-1*t) + 1/2 * Real.exp (-2*t)) := by
    funext t; simp only [Fin.sum_univ_two, hrow]; simp [ex43, twoStatePayoff, discount, gen, ex43g₂]; ring
  have hcont : Continuous
      (fun t : ℝ => ∑ j, NormedSpace.exp (t • gen (5/12) 0) 1 j * ex43 t j (gen (5/12) 0 j)) := by
    rw [hh]; fun_prop
  rw [concat_eq _ 1 hcont ε hε, payoff_eq, hh, Fin.sum_univ_two, hrow, hrow]
  have hint : ∫ t in (0:ℝ)..ε, 193/144 * (1/2 * Real.exp (-1*t) + 1/2 * Real.exp (-2*t))
      = 193/144 * ((1 - Real.exp (-1*ε))/2 + (1 - Real.exp (-2*ε))/4) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 193/144 * (-(1/2) * Real.exp (-1*t) - 1/4 * Real.exp (-2*t)))]
    · simp; ring
    · intro x _
      have d1 := ((hasDerivAt_id' x).const_mul (-1:ℝ)).exp
      have d2 := ((hasDerivAt_id' x).const_mul (-2:ℝ)).exp
      have := ((d1.const_mul (-(1/2):ℝ)).sub (d2.const_mul (1/4:ℝ))).const_mul (193/144:ℝ)
      refine this.congr_deriv ?_
      ring
    · exact (by fun_prop : Continuous fun t : ℝ =>
        193/144 * (1/2 * Real.exp (-1*t) + 1/2 * Real.exp (-2*t))).intervalIntegrable _ _
  rw [hint]
  simp only [V, dd]
  have h2 : Real.exp (-2 * ε) = Real.exp (-1 * ε) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have hy : Real.exp (-ε) < 1 := by
    have := Real.exp_lt_exp.mpr (show -ε < 0 by linarith); rwa [Real.exp_zero] at this
  rw [h2]
  norm_num
  nlinarith [sq_pos_of_pos (sub_pos.mpr hy)]


lemma erase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
lemma erase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

lemma gen_mem (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gen a b ∈ Controls (fun i : Fin 2 => GenRow i) := by
  intro i
  fin_cases i
  · refine ⟨fun j hj => ?_, ?_⟩
    · fin_cases j
      · exact absurd rfl hj
      · simpa [gen] using ha
    · simp [erase0, gen]
  · refine ⟨fun j hj => ?_, ?_⟩
    · fin_cases j
      · simpa [gen] using hb
      · exact absurd rfl hj
    · simp [erase1, gen]

lemma ctrl_gen (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q ∈ Controls (fun i : Fin 2 => GenRow i)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ Q = gen a b := by
  obtain ⟨h0n, h0d⟩ := hQ 0
  obtain ⟨h1n, h1d⟩ := hQ 1
  rw [erase0, Finset.sum_singleton] at h0d
  rw [erase1, Finset.sum_singleton] at h1d
  refine ⟨Q 0 1, Q 1 0, h0n 1 (by decide), h1n 0 (by decide), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gen, h0d, h1d]

lemma V_deriv (k : Fin 2) :
    HasDerivAt (V k) (-(95/288 + dd k / 4) - 2 * (95/576 + dd k / 6)) 0 := by
  have d1 := ((hasDerivAt_id' (0:ℝ)).const_mul (-1:ℝ)).exp
  have d2 := ((hasDerivAt_id' (0:ℝ)).const_mul (-2:ℝ)).exp
  have := (d1.const_mul (95/288 + dd k / 4)).add (d2.const_mul (95/576 + dd k / 6))
  refine this.congr_deriv ?_
  simp; ring

lemma eventually_of_deriv {ψ : ℝ → ℝ} {D : ℝ} (hD : HasDerivAt ψ D 0) (hDle : D ≤ 0)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), -η ≤ (ψ 0 - ψ ε) / ε := by
  have ht := hD.tendsto_slope_zero_right
  filter_upwards [ht.eventually (gt_mem_nhds (show D < D + η by linarith)),
    self_mem_nhdsWithin] with ε h1 h2
  simp only [zero_add, smul_eq_mul] at h1
  have h2' : (0:ℝ) < ε := h2
  have : (ψ 0 - ψ ε) / ε = -(ε⁻¹ * (ψ ε - ψ 0)) := by field_simp; ring
  rw [this]; linarith

lemma weak_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Fin 2) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      -η ≤ (payoff ex43 Qstar i - concatPayoff ex43 ε (gen a b) Qstar i) / ε := by
  obtain ⟨c, hcc, hc0, hcd, hexp⟩ := exp_gen_c a b ha hb
  have hE : ∀ (t : ℝ) (k : Fin 2), NormedSpace.exp (t • gen a b) i k
      = (if i = k then 1 else 0) + c t * gen a b i k := by
    intro t k; rw [hexp]; simp [Matrix.one_apply]
  have hh : (fun t : ℝ => ∑ j, NormedSpace.exp (t • gen a b) i j * ex43 t j (gen a b j))
      = fun t => ∑ j, ((if i = j then 1 else 0) + c t * gen a b i j) *
          (discount (1/2) 1 2 t * (if j = 0 then ex43g₁ (gen a b j 1) else ex43g₂ (gen a b j 0))) := by
    funext t; simp only [hE, ex43, twoStatePayoff]
  have hcont : Continuous
      (fun t : ℝ => ∑ j, NormedSpace.exp (t • gen a b) i j * ex43 t j (gen a b j)) := by
    rw [hh]; simp only [discount, Fin.sum_univ_two]; fun_prop
  have hI := (hcont.integral_hasStrictDerivAt 0 0).hasDerivAt
  have hD := hI.add
    ((((hasDerivAt_const (0:ℝ) (if i = 0 then (1:ℝ) else 0)).add
        (hcd.const_mul (gen a b i 0))).mul (V_deriv 0)).add
     (((hasDerivAt_const (0:ℝ) (if i = 1 then (1:ℝ) else 0)).add
        (hcd.const_mul (gen a b i 1))).mul (V_deriv 1)))
  refine (eventually_of_deriv hD ?_ η hη).mp ?_
  · fin_cases i
    · simp [hc0, Matrix.one_apply, Fin.sum_univ_two, V, dd, ex43, twoStatePayoff, discount, gen,
        ex43g₁]
      nlinarith [sq_nonneg (a - 5/12)]
    · simp [hc0, Matrix.one_apply, Fin.sum_univ_two, V, dd, ex43, twoStatePayoff, discount, gen,
        ex43g₂]
      split_ifs with hb7
      · nlinarith
      · nlinarith [sq_nonneg (b - 7/12)]
  · filter_upwards [self_mem_nhdsWithin] with ε hε h1
    have hε' : (0:ℝ) < ε := hε
    rw [concat_eq _ i hcont ε hε', payoff_eq, Fin.sum_univ_two, hE, hE]
    refine h1.trans_eq ?_
    fin_cases i <;> simp [hc0, Matrix.one_apply] <;> ring

end Ex43Aux

open StrongWeakEq.TwoState in
theorem solution :
    StrongWeakEq.Existence.IsWeakEquilibrium (fun i : Fin 2 => StrongWeakEq.Existence.GenRow i) ex43 Qstar ∧
      ¬ StrongWeakEq.Existence.IsStrongEquilibrium (fun i : Fin 2 => StrongWeakEq.Existence.GenRow i) ex43 Qstar := by
  refine ⟨⟨Ex43Aux.gen_mem _ _ (by norm_num) (by norm_num), fun Q hQ i η hη => ?_⟩, fun hS => ?_⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := Ex43Aux.ctrl_gen Q hQ
    exact Ex43Aux.weak_one a b ha hb i η hη
  · obtain ⟨ε, hε, h⟩ := hS.2 (gen (5/12) 0) (Ex43Aux.gen_mem _ _ (by norm_num) le_rfl) 1
    exact absurd (h ε ⟨hε, le_rfl⟩) (not_le.mpr (Ex43Aux.not_strong_pt ε hε))
