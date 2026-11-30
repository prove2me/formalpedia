-- Prove2me | solution 1 for Roberts1997.RWM.expect_abs_Wn_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:09:50.927913+00:00
-- url     : https://prove2.me/submissions/a891d23a-01c4-4d22-851a-86afbd5b2bc2

import Definitions.hex_f0.hex_28.Def_Roberts1997_RWM_IsRegularTarget
import Definitions.hex_0d.hex_8f.Def_Roberts1997_RWM_ProofObjects

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace Roberts1997.RWM.G

/-- The constant `E[(Z² - 1)²]` for `Z ~ N(0,1)`. -/
noncomputable def M4 : ℝ := ∫ t, (t ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)

theorem M4_nonneg : 0 ≤ M4 := integral_nonneg fun z => sq_nonneg _

theorem int_poly : Integrable (fun z : ℝ => (z ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
  have h4 : Integrable (fun z : ℝ => ‖(id z : ℝ)‖ ^ 4) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
  refine Integrable.mono' (h4.add (integrable_const 1)) (by fun_prop) (ae_of_all _ fun z => ?_)
  show ‖(z ^ 2 - 1) ^ 2‖ ≤ ‖(id z : ℝ)‖ ^ 4 + 1
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), id, Real.norm_eq_abs]
  have : |z| ^ 4 = z ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  rw [this]; nlinarith [sq_nonneg z]

theorem map_std (m : ℝ) (v : ℝ≥0) :
    gaussianReal m v = (gaussianReal 0 1).map (fun z => Real.sqrt v * z + m) := by
  have h1 : (gaussianReal 0 1).map (fun z => Real.sqrt v * z + m) =
      ((gaussianReal 0 1).map (fun z => Real.sqrt v * z)).map (· + m) := by
    rw [Measure.map_map (measurable_add_const m) (measurable_const_mul _)]; rfl
  rw [h1, gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 1
  · ring
  · ext; simp [Real.sq_sqrt v.2]

theorem mom (m : ℝ) (v : ℝ≥0) :
    Integrable (fun t => ((t - m) ^ 2 - (v : ℝ)) ^ 2) (gaussianReal m v) ∧
    Integrable (fun t => (t - m) ^ 2 - (v : ℝ)) (gaussianReal m v) ∧
    ∫ t, ((t - m) ^ 2 - (v : ℝ)) ∂(gaussianReal m v) = 0 ∧
    ∫ t, ((t - m) ^ 2 - (v : ℝ)) ^ 2 ∂(gaussianReal m v) = (v : ℝ) ^ 2 * M4 := by
  have hm : Measurable (fun z : ℝ => Real.sqrt v * z + m) := by fun_prop
  have key : ∀ z : ℝ, ((Real.sqrt v * z + m - m) ^ 2 - (v : ℝ)) = (v : ℝ) * (z ^ 2 - 1) := by
    intro z
    have : Real.sqrt v ^ 2 = (v : ℝ) := Real.sq_sqrt v.2
    calc _ = Real.sqrt v ^ 2 * z ^ 2 - v := by ring
      _ = _ := by rw [this]; ring
  have i2 : Integrable (fun t => ((t - m) ^ 2 - (v : ℝ)) ^ 2) (gaussianReal m v) := by
    rw [map_std m v, integrable_map_measure (by fun_prop) hm.aemeasurable]
    have : (fun t => ((t - m) ^ 2 - (v : ℝ)) ^ 2) ∘ (fun z : ℝ => Real.sqrt v * z + m) =
        fun z => (v : ℝ) ^ 2 * (z ^ 2 - 1) ^ 2 := by
      funext z; simp only [Function.comp, key]; ring
    rw [this]; exact int_poly.const_mul _
  have i1 : Integrable (fun t => (t - m) ^ 2 - (v : ℝ)) (gaussianReal m v) := by
    have hsq : Integrable (fun t : ℝ => ‖(id t : ℝ)‖ ^ 2) (gaussianReal m v) :=
      (memLp_id_gaussianReal (μ := m) (v := v) 2).integrable_norm_pow (by norm_num)
    have : Integrable (fun t : ℝ => (t - m) ^ 2) (gaussianReal m v) := by
      have e : (fun t : ℝ => (t - m) ^ 2) = fun t => ‖(id t : ℝ)‖ ^ 2 - 2 * m * t + m ^ 2 := by
        funext t; simp only [id, Real.norm_eq_abs, sq_abs]; ring
      rw [e]
      exact (hsq.sub ((memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl
        |>.const_mul (2 * m))).add (integrable_const _)
    exact this.sub (integrable_const _)
  refine ⟨i2, i1, ?_, ?_⟩
  · have hv : ∫ t, (t - m) ^ 2 ∂(gaussianReal m v) = v := by
      have := variance_fun_id_gaussianReal (μ := m) (v := v)
      rw [variance_eq_integral measurable_id'.aemeasurable] at this
      simpa [integral_id_gaussianReal] using this
    rw [integral_sub (i1.add (integrable_const (v:ℝ)) |>.congr (ae_of_all _ (by intro t; simp)))
      (integrable_const _), hv]
    simp
  · rw [map_std m v, integral_map hm.aemeasurable (by fun_prop)]
    simp only [key]
    simp_rw [mul_pow]
    rw [integral_const_mul]; rfl

/-- `|L''| ≤ K` for `L = log f`. -/
theorem logD2_bound {f : ℝ → ℝ} (hf : IsRegularTarget f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |deriv (deriv (fun z => Real.log (f z))) y| ≤ K := by
  obtain ⟨K, hK⟩ := hf.lipschitz_logDeriv
  refine ⟨K, K.2, fun y => ?_⟩
  have hd : deriv (fun z => Real.log (f z)) = fun x => deriv f x / f x := by
    funext x
    have hdf : DifferentiableAt ℝ f x := (hf.contDiff.differentiable (by norm_num)) x
    exact (hdf.hasDerivAt.log (hf.pos x).ne').deriv
  rw [hd]
  simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := y) hK

section Pi

variable {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0)

theorem lin_int (i : Fin n) :
    Integrable (fun y : Fin n → ℝ => (y i - m i) ^ 2 - (v : ℝ))
      (Measure.pi fun k => gaussianReal (m k) v) := by
  have hp := measurePreserving_eval (μ := fun k => gaussianReal (m k) v) i
  have h := (mom (m i) v).2.1
  rw [← hp.map_eq, integrable_map_measure (by fun_prop) hp.measurable.aemeasurable] at h
  exact h

theorem sq_int (i : Fin n) :
    Integrable (fun y : Fin n → ℝ => ((y i - m i) ^ 2 - (v : ℝ)) ^ 2)
      (Measure.pi fun k => gaussianReal (m k) v) := by
  have hp := measurePreserving_eval (μ := fun k => gaussianReal (m k) v) i
  have h := (mom (m i) v).1
  rw [← hp.map_eq, integrable_map_measure (by fun_prop) hp.measurable.aemeasurable] at h
  exact h

theorem pair_int (i j : Fin n) :
    Integrable (fun y : Fin n → ℝ => ((y i - m i) ^ 2 - (v : ℝ)) * ((y j - m j) ^ 2 - (v : ℝ)))
      (Measure.pi fun k => gaussianReal (m k) v) := by
  refine Integrable.mono' ((sq_int m v i).add (sq_int m v j)) (by fun_prop)
    (ae_of_all _ fun y => ?_)
  set a := (y i - m i) ^ 2 - (v : ℝ)
  set b := (y j - m j) ^ 2 - (v : ℝ)
  show ‖a * b‖ ≤ a ^ 2 + b ^ 2
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|), abs_nonneg a, abs_nonneg b]

theorem pair_integral (i j : Fin n) :
    ∫ y, ((y i - m i) ^ 2 - (v : ℝ)) * ((y j - m j) ^ 2 - (v : ℝ))
      ∂(Measure.pi fun k => gaussianReal (m k) v) = if i = j then (v : ℝ) ^ 2 * M4 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    have hp := measurePreserving_eval (μ := fun k => gaussianReal (m k) v) i
    have e : (fun y : Fin n → ℝ => ((y i - m i) ^ 2 - (v : ℝ)) * ((y i - m i) ^ 2 - (v : ℝ))) =
        fun y => (fun t => ((t - m i) ^ 2 - (v : ℝ)) ^ 2) (Function.eval i y) := by
      funext y; simp [sq]
    have h := integral_map (μ := Measure.pi fun k => gaussianReal (m k) v)
      hp.measurable.aemeasurable (f := fun t => ((t - m i) ^ 2 - (v : ℝ)) ^ 2)
      (Continuous.aestronglyMeasurable (by fun_prop))
    rw [hp.map_eq] at h
    rw [e, ← h]
    exact (mom (m i) v).2.2.2
  · simp only [hij, if_false]
    classical
    let F : Fin n → ℝ → ℝ := fun k t =>
      if k = i then (t - m i) ^ 2 - (v : ℝ) else if k = j then (t - m j) ^ 2 - (v : ℝ) else 1
    have hprod : ∀ y : Fin n → ℝ, ∏ k, F k (y k) =
        ((y i - m i) ^ 2 - (v : ℝ)) * ((y j - m j) ^ 2 - (v : ℝ)) := by
      intro y
      rw [Finset.prod_eq_mul_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij
        (fun c _ hc => by simp [F, hc.1, hc.2])]
      simp [F, Ne.symm hij]
    calc _ = ∫ y, ∏ k, F k (y k) ∂(Measure.pi fun k => gaussianReal (m k) v) := by
          congr 1; funext y; exact (hprod y).symm
      _ = ∏ k, ∫ t, F k t ∂(gaussianReal (m k) v) := integral_fintype_prod_eq_prod _
      _ = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp only [F, if_true]
          exact (mom (m i) v).2.2.1

end Pi

theorem card_rest_le (n : ℕ) (hn : 2 ≤ n) :
    ((Finset.univ.filter (fun i : Fin n => i.val ≠ 0)).card : ℝ) ≤ (n : ℝ) - 1 := by
  have h0 : 0 < n := by omega
  have hsub : Finset.univ.filter (fun i : Fin n => i.val ≠ 0) ⊆
      Finset.univ.erase ⟨0, h0⟩ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro h; exact hi (by rw [h])
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [← h1]; exact_mod_cast this

theorem abs_le_of_sq (z ε : ℝ) (hε : 0 < ε) : |z| ≤ z ^ 2 / ε + ε / 4 := by
  have h : ε * |z| ≤ z ^ 2 + ε ^ 2 / 4 := by
    nlinarith [sq_nonneg (|z| - ε / 2), sq_abs z]
  have e : z ^ 2 / ε + ε / 4 = (z ^ 2 + ε ^ 2 / 4) / ε := by field_simp
  rw [e, le_div_iff₀ hε]; linarith

end Roberts1997.RWM.G

open Roberts1997.RWM in
theorem solution (f : ℝ → ℝ) (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x ∈ Fn f n,
      Integrable (Wn f n l x) (proposal n l x) ∧
      ∫ y, |Wn f n l x y| ∂(proposal n l x) ≤ ε := by
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := G.logD2_bound hf
  set A : ℝ := K ^ 2 * G.M4 * l ^ 4 with hA
  have hA0 : 0 ≤ A := by have := G.M4_nonneg; positivity
  have ev1 : ∀ᶠ n : ℕ in atTop, l ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 8) ≤ ε / 2 := by
    have h : Tendsto (fun n : ℕ => l ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 8)) atTop (nhds 0) := by
      have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp
        tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul (l ^ 2)
      rw [mul_zero] at h2
      refine h2.congr (fun n => ?_)
      simp only [Function.comp]
      congr 2; ring
    exact h.eventually (ge_mem_nhds (by linarith))
  have ev2 : ∀ᶠ n : ℕ in atTop, A / ((n : ℝ) - 1) ≤ ε ^ 2 := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (A / ε ^ 2) + 2)] with n hn
    have hn' : ((Nat.ceil (A / ε ^ 2) : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast hn
    have hc := Nat.le_ceil (A / ε ^ 2)
    have hpos : 0 < (n : ℝ) - 1 := by
      have := Nat.cast_nonneg (α := ℝ) (Nat.ceil (A / ε ^ 2)); linarith
    rw [div_le_iff₀ hpos]
    have e : A = ε ^ 2 * (A / ε ^ 2) := by field_simp
    rw [e]
    have : A / ε ^ 2 ≤ (n : ℝ) - 1 := by linarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  filter_upwards [eventually_ge_atTop 2, ev1, ev2] with n hn h1 h2 x hx
  -- notation
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  set v : ℝ≥0 := (sigmaSq n l).toNNReal with hvdef
  have hv : (v : ℝ) = l ^ 2 / ((n : ℝ) - 1) := by
    rw [hvdef, Real.coe_toNNReal _ (by unfold sigmaSq; exact div_nonneg (sq_nonneg _) (by linarith))]
    rfl
  set S := Finset.univ.filter (fun i : Fin n => i.val ≠ 0) with hS
  set a : Fin n → ℝ := fun i => deriv (deriv (fun z => Real.log (f z))) (x i) with ha
  set b : Fin n → ℝ := fun i => (deriv (fun z => Real.log (f z)) (x i)) ^ 2 with hb
  set μ : MeasureTheory.Measure (Fin n → ℝ) := Measure.pi fun k => gaussianReal (x k) v with hμ
  have hprop : proposal n l x = μ := rfl
  set Z : (Fin n → ℝ) → ℝ := fun y => ∑ i ∈ S, a i / 2 * ((y i - x i) ^ 2 - (v : ℝ)) with hZ
  set C : ℝ := ∑ i ∈ S, (a i / 2 * (v : ℝ) + l ^ 2 / (2 * ((n : ℝ) - 1)) * b i) with hC
  have hW : ∀ y, Wn f n l x y = Z y + C := by
    intro y
    simp only [Wn, hZ, hC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [ha, hb]; ring
  have hCeq : C = l ^ 2 / 2 * (Rn f n x - Sn f n x) := by
    rw [hC]; unfold Rn Sn
    simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hne : (n : ℝ) - 1 ≠ 0 := by linarith
    simp only [ha, hb]; rw [hv]; field_simp; ring
  have hCb : |C| ≤ ε / 2 := by
    rw [hCeq]
    obtain ⟨hR, hSn⟩ := hx
    have : |Rn f n x - Sn f n x| ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
      have := abs_sub_le (Rn f n x) (fisherI f) (Sn f n x)
      rw [abs_sub_comm (fisherI f)] at this; linarith
    rw [abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg l]
  -- integrability
  have hZint : Integrable Z μ := by
    refine integrable_finsetSum _ (fun i _ => ?_)
    exact (G.lin_int x v i).const_mul _
  have hZsq : ∀ y, Z y ^ 2 = ∑ i ∈ S, ∑ j ∈ S,
      (a i / 2 * (a j / 2)) * (((y i - x i) ^ 2 - (v : ℝ)) * ((y j - x j) ^ 2 - (v : ℝ))) := by
    intro y; rw [sq, hZ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
  have hZ2int : Integrable (fun y => Z y ^ 2) μ := by
    simp_rw [hZsq]
    refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
    exact (G.pair_int x v i j).const_mul _
  have hZ2 : ∫ y, Z y ^ 2 ∂μ ≤ ε ^ 2 / 4 := by
    simp_rw [hZsq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (G.pair_int x v i j).const_mul _))]
    have e1 : ∀ i ∈ S, ∫ y, ∑ j ∈ S, (a i / 2 * (a j / 2)) *
        (((y i - x i) ^ 2 - (v : ℝ)) * ((y j - x j) ^ 2 - (v : ℝ))) ∂μ =
        (a i / 2) ^ 2 * ((v : ℝ) ^ 2 * G.M4) := by
      intro i hi
      rw [integral_finsetSum _ (fun j _ => (G.pair_int x v i j).const_mul _)]
      simp_rw [integral_const_mul, G.pair_integral]
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq S i, if_pos hi]; ring
    rw [Finset.sum_congr rfl e1]
    have hb2 : ∀ i ∈ S, (a i / 2) ^ 2 * ((v : ℝ) ^ 2 * G.M4) ≤
        (K / 2) ^ 2 * ((v : ℝ) ^ 2 * G.M4) := by
      intro i _
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) G.M4_nonneg)
      have := hK (x i)
      have h' : |a i / 2| ≤ K / 2 := by
        rw [abs_div, abs_two]; simp only [ha]; linarith
      calc (a i / 2) ^ 2 = |a i / 2| ^ 2 := (sq_abs _).symm
        _ ≤ (K / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h' 2
    refine (Finset.sum_le_sum hb2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := G.card_rest_le n hn
    have hpos : 0 < (n : ℝ) - 1 := by linarith
    have hT : (K / 2) ^ 2 * ((v : ℝ) ^ 2 * G.M4) ≥ 0 := by
      have := G.M4_nonneg; positivity
    calc (S.card : ℝ) * ((K / 2) ^ 2 * ((v : ℝ) ^ 2 * G.M4))
        ≤ ((n : ℝ) - 1) * ((K / 2) ^ 2 * ((v : ℝ) ^ 2 * G.M4)) :=
          mul_le_mul_of_nonneg_right hcard hT
      _ = A / ((n : ℝ) - 1) / 4 := by
          rw [hv, hA]; field_simp; ring
      _ ≤ ε ^ 2 / 4 := by linarith
  have hZabs : ∫ y, |Z y| ∂μ ≤ ε / 2 := by
    calc ∫ y, |Z y| ∂μ ≤ ∫ y, (Z y ^ 2 / ε + ε / 4) ∂μ :=
          integral_mono hZint.abs ((hZ2int.div_const ε).add (integrable_const _))
            (fun y => G.abs_le_of_sq (Z y) ε hε)
      _ = (∫ y, Z y ^ 2 ∂μ) / ε + ε / 4 := by
          rw [integral_add (hZ2int.div_const ε) (integrable_const _), integral_div]
          simp
      _ ≤ (ε ^ 2 / 4) / ε + ε / 4 := by
          gcongr
      _ = ε / 2 := by field_simp; ring
  have hWfun : Wn f n l x = fun y => Z y + C := funext hW
  rw [hprop, hWfun]
  refine ⟨hZint.add (integrable_const C), ?_⟩
  calc ∫ y, |Z y + C| ∂μ ≤ ∫ y, (|Z y| + |C|) ∂μ :=
        integral_mono (hZint.add (integrable_const C)).abs (hZint.abs.add (integrable_const _))
          (fun y => abs_add_le _ _)
    _ = ∫ y, |Z y| ∂μ + |C| := by
        rw [integral_add hZint.abs (integrable_const _)]; simp
    _ ≤ ε := by linarith
