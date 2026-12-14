-- Prove2me | solution 1 for ArbLindbladLearn.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:47:20.549813+00:00
-- url     : https://prove2.me/submissions/30c47caa-972b-4f68-82e8-a5a1900105ac

import Mathlib
import Definitions.hex_66.hex_b1.Def_ArbLindbladLearn_lagDeriv0

set_option autoImplicit false
open ArbLindbladLearn Polynomial
noncomputable section
namespace Endpoint
open Polynomial.Chebyshev

lemma node_zero (q : ℕ) (T : ℝ) : chebNode q T 0 = 0 := by
  simp [chebNode]

lemma node_mem (q i : ℕ) {T : ℝ} (hT : 0 < T) :
    chebNode q T i ∈ Set.Icc 0 T := by
  change T / 2 * (1 - node q i) ∈ Set.Icc 0 T
  have h : node q i ∈ Set.Icc (-1) 1 := node_mem_Icc
  constructor
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr h.2)
  · nlinarith [h.1]

lemma node_strict (q : ℕ) {T : ℝ} (hT : 0 < T) :
    StrictMonoOn (chebNode q T) (Finset.range (q+1)) := by
  intro i hi j hj hij
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (strictAntiOn_node q hi hj hij) 1)
    (show (0:ℝ) < T / 2 by positivity)

lemma weight_eval (q i : ℕ) (T : ℝ) :
    lagDeriv0 q T i = eval 0 (derivative (Lagrange.basis (Finset.range (q+1))
      (chebNode q T) i)) := by
  rw [← Polynomial.deriv, lagDeriv0]
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C,
    eval_sub, eval_X, div_eq_mul_inv, mul_comm]

lemma interp_deriv (q : ℕ) (T : ℝ) (f : ℝ → ℝ) :
    eval 0 (derivative (Lagrange.interpolate (Finset.range (q+1))
      (chebNode q T) (fun i => f (chebNode q T i)))) =
    endpointRule q T f := by
  simp only [endpointRule, weight_eval, Lagrange.interpolate_apply, map_sum, derivative_C_mul,
    eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- One application of Rolle's theorem per consecutive pair of zeros. -/
lemma interlace {q : ℕ} {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt f (f' x) (Set.Ici 0) x)
    (v : ℕ → ℝ) (hv : ∀ i ≤ q+1, 0 ≤ v i ∧ f (v i) = 0)
    (hs : ∀ i < q+1, v i < v (i+1)) :
    ∃ w : ℕ → ℝ, (∀ i ≤ q, 0 < w i ∧ f' (w i) = 0) ∧
      ∀ i < q, w i < w (i+1) := by
  have hex : ∀ i : ℕ, ∃ x : ℝ, i ≤ q → x ∈ Set.Ioo (v i) (v (i+1)) ∧ f' x = 0 := by
    intro i
    by_cases hi : i ≤ q
    · have hn := (hv i (by omega)).1
      have hh := exists_hasDerivAt_eq_zero (f := f) (f' := f') (hs i (by omega))
        (fun x hx => ((hd x (hn.trans hx.1)).continuousWithinAt.mono
          (fun y hy => hn.trans hy.1)))
        ((hv i (by omega)).2.trans (hv (i+1) (by omega)).2.symm)
        (fun x hx => (hd x (hn.trans hx.1.le)).hasDerivAt (Ici_mem_nhds (hn.trans_lt hx.1)))
      obtain ⟨x, hx, he⟩ := hh
      exact ⟨x, fun _ => ⟨hx,he⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose w hw using hex
  refine ⟨w, fun i hi => ⟨(hv i (by omega)).1.trans_lt (hw i hi).1.1, (hw i hi).2⟩, ?_⟩
  exact fun i hi => (hw i hi.le).1.2.trans (hw (i+1) hi).1.1

lemma repeated (q : ℕ) (g : ℕ → ℝ → ℝ)
    (hd : ∀ k < q, ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt (g k) (g (k+1) x) (Set.Ici 0) x)
    (v : ℕ → ℝ) (hv : ∀ i ≤ q, 0 ≤ v i ∧ g 0 (v i) = 0)
    (hs : ∀ i < q, v i < v (i+1)) : ∃ x : ℝ, 0 ≤ x ∧ g q x = 0 := by
  induction q generalizing g v with
  | zero => exact ⟨v 0, hv 0 le_rfl⟩
  | succ q ih =>
    obtain ⟨w, hw, hs'⟩ := interlace (hd 0 (by omega)) v hv hs
    exact ih (fun k => g (k+1)) (fun k hk => hd (k+1) (by omega)) w
      (fun i hi => ⟨(hw i hi).1.le, (hw i hi).2⟩) hs'

lemma double_zero (q : ℕ) (g : ℕ → ℝ → ℝ)
    (hd : ∀ k ≤ q, ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt (g k) (g (k+1) x) (Set.Ici 0) x)
    (v : ℕ → ℝ) (hv : ∀ i ≤ q, 0 ≤ v i ∧ g 0 (v i) = 0)
    (hs : ∀ i < q, v i < v (i+1)) (h0 : g 1 0 = 0) :
    ∃ x : ℝ, 0 ≤ x ∧ g (q+1) x = 0 := by
  cases q with
  | zero => exact ⟨0, le_rfl, h0⟩
  | succ q =>
    obtain ⟨w, hw, hs'⟩ := interlace (hd 0 (by omega)) v hv hs
    apply repeated (q+1) (fun k => g (k+1)) (fun k hk => hd (k+1) (by omega))
      (Nat.casesOn · (0:ℝ) w)
    · rintro (_|i) hi
      · exact ⟨le_rfl, h0⟩
      · exact ⟨(hw i (by omega)).1.le, (hw i (by omega)).2⟩
    · rintro (_|i) hi
      · exact (hw 0 (by omega)).1
      · exact hs' i (by omega)

lemma nodal_iter (q : ℕ) (v : ℕ → ℝ) :
    derivative^[q+1] (Lagrange.nodal (Finset.range (q+1)) v) = C ((q+1).factorial : ℝ) := by
  let w := Lagrange.nodal (Finset.range (q+1)) v
  have hw : w.degree = ↑(q+1) := by simp [w, Lagrange.degree_nodal]
  have hm : w.Monic := Lagrange.nodal_monic
  have hdeg : (w - X^(q+1)).degree < ↑(q+1) := by
    rw [← hw]
    exact degree_sub_lt_left (by simpa using hw) hm.ne_zero (by simp [hm.leadingCoeff])
  have h := iterate_derivative_eq_zero_of_degree_lt (k := q+1) hdeg
  rw [iterate_derivative_sub, sub_eq_zero, iterate_derivative_X_pow_eq_C_mul] at h
  rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one] at h
  exact h

lemma bound_nodal {q : ℕ} {T : ℝ} (hT : 0 < T) :
    let w := Lagrange.nodal (Finset.range (q+1)) (chebNode q T)
    eval 0 (derivative w) ≠ 0 ∧ |eval 0 (derivative w)| ≤ T ^ q := by
  let s := Finset.range (q+1)
  let v := chebNode q T
  have hz : 0 ∈ s := by simp [s]
  have h0 : v 0 = 0 := node_zero q T
  have he := Lagrange.eval_nodal_derivative_eval_node_eq (v := v) hz
  rw [h0, Lagrange.eval_nodal] at he
  dsimp only
  rw [he]
  constructor
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hi' := Finset.mem_erase.mp hi
    change (0:ℝ) - v i ≠ 0
    rw [sub_ne_zero, ← h0]
    exact ((node_strict q hT).injOn.ne hz hi'.2 hi'.1.symm)
  · rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _ ∈ s.erase 0, T := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (by
        intro i _
        rw [zero_sub, abs_neg, abs_of_nonneg (node_mem q i hT).1]
        exact (node_mem q i hT).2)
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem hz]; simp [s]

lemma rule_error (q : ℕ) (K : ℝ) (hK : 0 < K) (F : ℕ → ℝ → ℝ)
    (hd : ∀ k ≤ q, ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt (F k) (F (k+1) x) (Set.Ici 0) x)
    (hmax : ∀ x : ℝ, 0 ≤ x → |F (q+1) x| ≤ K ^ (q+1)) :
    |F 1 0 - endpointRule q (1/K) (F 0)| ≤ K / (q+1).factorial := by
  let T := 1 / K
  have hT : 0 < T := by unfold T; positivity
  let s := Finset.range (q+1)
  let v := chebNode q T
  let p := Lagrange.interpolate s v (fun i => F 0 (v i))
  let w := Lagrange.nodal s v
  let c := (F 1 0 - eval 0 (derivative p)) / eval 0 (derivative w)
  let g : ℕ → ℝ → ℝ := fun k x =>
    F k x - eval x (derivative^[k] p) - c * eval x (derivative^[k] w)
  have hj : Set.InjOn v s := (node_strict q hT).injOn
  have hpd : derivative^[q+1] p = 0 := by
    apply iterate_derivative_eq_zero_of_degree_lt
    simpa [p, s] using Lagrange.degree_interpolate_lt (fun i => F 0 (v i)) hj
  have hw : derivative^[q+1] w = C ((q+1).factorial : ℝ) := nodal_iter q v
  have hgd : ∀ k ≤ q, ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (g k) (g (k+1) x) (Set.Ici 0) x := by
    intro k hk x hx
    simp only [g, Function.iterate_succ_apply']
    exact ((hd k hk x hx).sub ((derivative^[k] p).hasDerivAt x).hasDerivWithinAt).sub
      (((derivative^[k] w).hasDerivAt x).hasDerivWithinAt.const_mul c)
  have hv : ∀ i ≤ q, 0 ≤ v i ∧ g 0 (v i) = 0 := by
    intro i hi
    have hi' : i ∈ s := Finset.mem_range_succ_iff.mpr hi
    refine ⟨(node_mem q i hT).1, ?_⟩
    simp only [g, Function.iterate_zero_apply, p, w, Lagrange.eval_interpolate_at_node _ hj hi',
      Lagrange.eval_nodal_at_node hi', sub_self, mul_zero]
  have hs : ∀ i < q, v i < v (i+1) := fun i hi =>
    node_strict q hT (Finset.mem_range_succ_iff.mpr hi.le) (Finset.mem_range_succ_iff.mpr hi)
      (Nat.lt_succ_self i)
  obtain ⟨hne, hprod⟩ := bound_nodal (q := q) hT
  have hc : c * eval 0 (derivative w) = F 1 0 - eval 0 (derivative p) := div_mul_cancel₀ _ hne
  have h0 : g 1 0 = 0 := by simp only [g, Function.iterate_one, hc, sub_self]
  obtain ⟨x, hx, hEq⟩ := double_zero q g hgd v hv hs h0
  simp only [g, hpd, hw, eval_zero, eval_C, sub_zero, sub_eq_zero] at hEq
  have hval := hmax x hx
  rw [hEq, abs_mul, Nat.abs_cast] at hval
  rw [← interp_deriv, ← hc, abs_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (q+1).factorial)).mpr
  rw [mul_right_comm]
  exact (mul_le_mul hval hprod (abs_nonneg _) (by positivity)).trans (by
    unfold T
    rw [pow_succ, div_pow, one_pow]
    field_simp
    exact le_rfl)

lemma project_error (q : ℕ) (K : ℝ) (hK : 0 < K) (f : ℝ → ℂ)
    (h : ∀ k ≤ q, DifferentiableOn ℝ (iteratedDerivWithin k f (Set.Ici 0)) (Set.Ici 0))
    (hb : ∀ x : ℝ, 0 ≤ x → ‖iteratedDerivWithin (q+1) f (Set.Ici 0) x‖ ≤ K ^ (q+1))
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
    |L (derivWithin f (Set.Ici 0) 0 - endpointRuleC q (1/K) f)| ≤ K / (q+1).factorial := by
  let F := fun k x => L (iteratedDerivWithin k f (Set.Ici 0) x)
  have hd : ∀ k ≤ q, ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (F k) (F (k+1) x) (Set.Ici 0) x := by
    intro k hk x hx
    simp only [F, iteratedDerivWithin_succ]
    exact L.hasFDerivAt.comp_hasDerivWithinAt x (h k hk x hx).hasDerivWithinAt
  have h' := rule_error q K hK F hd fun x hx => (hL _).trans (hb x hx)
  simp only [F, iteratedDerivWithin_succ, iteratedDerivWithin_zero, endpointRule] at h'
  simp only [map_sub, endpointRuleC, map_sum, ← Complex.real_smul, map_smul, smul_eq_mul]
  exact h'

end Endpoint
open Endpoint

theorem solution (q : ℕ) (hq : 0 < q) (K : ℝ) (hK : 0 < K) :
    (∀ f : ℝ → ℝ,
      (∀ k ≤ q, DifferentiableOn ℝ (iteratedDerivWithin k f (Set.Ici 0)) (Set.Ici 0)) →
      (∀ x : ℝ, 0 ≤ x → |iteratedDerivWithin (q + 1) f (Set.Ici 0) x| ≤ K ^ (q + 1)) →
      |derivWithin f (Set.Ici 0) 0 - endpointRule q (1 / K) f| ≤ K / (q + 1).factorial) ∧
    (∀ f : ℝ → ℂ,
      (∀ k ≤ q, DifferentiableOn ℝ (iteratedDerivWithin k f (Set.Ici 0)) (Set.Ici 0)) →
      (∀ x : ℝ, 0 ≤ x → ‖iteratedDerivWithin (q + 1) f (Set.Ici 0) x‖ ≤ K ^ (q + 1)) →
      ‖derivWithin f (Set.Ici 0) 0 - endpointRuleC q (1 / K) f‖ ≤
        Real.sqrt 2 * K / (q + 1).factorial) := by
  obtain ⟨q₀, hq₀⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [hq₀]
  let q := q₀ + 1
  constructor
  · intro f hd hb
    let F := fun k => iteratedDerivWithin k f (Set.Ici 0)
    have h : ∀ k ≤ q, ∀ x : ℝ, 0 ≤ x →
        HasDerivWithinAt (F k) (F (k+1) x) (Set.Ici 0) x := by
      intro k hk x hx
      rw [show F (k+1) = derivWithin (F k) (Set.Ici 0) from iteratedDerivWithin_succ]
      exact (hd k hk x hx).hasDerivWithinAt
    simpa only [F, iteratedDerivWithin_succ, iteratedDerivWithin_zero] using
      rule_error q K hK F h hb
  · intro f hd hb
    let z := derivWithin f (Set.Ici 0) 0 - endpointRuleC q (1/K) f
    have hr : |z.re| ≤ K / (q+1).factorial :=
      project_error q K hK f hd hb Complex.reCLM Complex.abs_re_le_norm
    have hi : |z.im| ≤ K / (q+1).factorial :=
      project_error q K hK f hd hb Complex.imCLM Complex.abs_im_le_norm
    change ‖z‖ ≤ _
    apply le_of_sq_le_sq _ (by positivity)
    rw [Complex.sq_norm, Complex.normSq_apply, mul_div_assoc, mul_pow, Real.sq_sqrt
      (by positivity : (0:ℝ) ≤ 2)]
    have hr' := pow_le_pow_left₀ (abs_nonneg _) hr 2
    have hi' := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hr' hi'
    linarith
