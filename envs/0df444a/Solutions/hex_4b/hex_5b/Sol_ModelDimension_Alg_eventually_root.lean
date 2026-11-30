-- Prove2me | solution 1 for ModelDimension.Alg.eventually_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:45:48.251654+00:00
-- url     : https://prove2.me/submissions/9eb16924-0f11-4052-b786-931ba36c2946

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot
import Theorems.hex_1e.hex_ef.Thm_ModelDimension_Alg_exists_small

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg
variable {K : Type} [NormedField K]
namespace ModelDimension.Alg
theorem _root_.solution (hH : HenselN K) {π : K} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) {T A : Type} [TopologicalSpace T]
    [CommRing A] (ev : T → (A →+* K)) (hev : ∀ r, Continuous fun t => ev t r) (f : A[X]) (t₀ : T) (x₀ : K)
    (hf : f.eval₂ (ev t₀) x₀ = 0) (hf' : f.derivative.eval₂ (ev t₀) x₀ ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ t in 𝓝 t₀, ∃ x, ‖x - x₀‖ < r ∧ f.eval₂ (ev t) x = 0 := by
  classical
  have hcont : ∀ (p : A[X]) (y : K), Continuous fun t => p.eval₂ (ev t) y := by
    intro p y
    have h : ∀ t, p.eval₂ (ev t) y = ∑ n ∈ p.support, ev t (p.coeff n) * y ^ n := fun t => by
      rw [eval₂_eq_sum, Polynomial.sum]
    exact (continuous_finsetSum _ fun n _ => (hev _).mul continuous_const).congr
      fun t => (h t).symm
  have hcoef : ∀ (q : K[X]) (k : ℕ), Continuous fun t => ((f.map (ev t)).comp q).coeff k := by
    intro q k
    have h : ∀ t, ((f.map (ev t)).comp q).coeff k =
        ∑ n ∈ f.support, ev t (f.coeff n) * (q ^ n).coeff k := fun t => by
      rw [Polynomial.comp, eval₂_map, eval₂_eq_sum, Polynomial.sum, finset_sum_coeff]
      simp only [RingHom.coe_comp, RingHom.comp_apply, Function.comp_apply, coeff_C_mul]
    exact (continuous_finsetSum _ fun n _ => (hev _).mul continuous_const).congr
      fun t => (h t).symm
  obtain ⟨p, hp⟩ : ∃ p : T → K[X], ∀ t, p t = (f.map (ev t)).comp (C x₀ + X) :=
    ⟨_, fun _ => rfl⟩
  have hpc : ∀ k, Continuous fun t => (p t).coeff k := fun k =>
    (hcoef (C x₀ + X) k).congr fun t => by rw [hp]
  have hpdeg : ∀ t, (p t).natDegree ≤ f.natDegree := by
    intro t
    rw [hp]
    refine natDegree_comp_le.trans ?_
    have hq : (C x₀ + X : K[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
    calc (f.map (ev t)).natDegree * (C x₀ + X).natDegree ≤ f.natDegree * 1 :=
          Nat.mul_le_mul natDegree_map_le hq
      _ = f.natDegree := mul_one _
  have hpeval : ∀ t y, (p t).eval y = f.eval₂ (ev t) (x₀ + y) := by
    intro t y
    rw [hp, eval_comp, eval_map]
    simp
  have hpderiv : ∀ t, (derivative (p t)).eval 0 = f.derivative.eval₂ (ev t) x₀ := by
    intro t
    rw [hp, derivative_comp, eval_mul, eval_comp, derivative_map, eval_map]
    simp
  have hb0 : (p t₀).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, hpeval, add_zero, hf]
  obtain ⟨N, hN0, hN⟩ := ModelDimension.Alg.exists_small h0 h1
    (Finset.range (f.natDegree + 1)) (fun k => (p t₀).coeff k)
  have hl1 : ‖π ^ N‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) h1.le
  generalize π ^ N = l at hN0 hN hl1
  have hat : ∀ k ∈ Finset.range (f.natDegree + 1), ‖l ^ k * (p t₀).coeff k‖ < 1 := by
    intro k hk
    cases k with
    | zero => simp [hb0]
    | succ j =>
      rw [pow_succ, mul_assoc, norm_mul]
      calc ‖l ^ j‖ * ‖l * (p t₀).coeff (j + 1)‖ ≤ ‖l * (p t₀).coeff (j + 1)‖ :=
            mul_le_of_le_one_left (norm_nonneg _)
              (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hl1)
        _ < 1 := hN _ hk
  have E1 : ∀ᶠ t in 𝓝 t₀, ∀ k ∈ Finset.range (f.natDegree + 1), ‖l ^ k * (p t).coeff k‖ < 1 := by
    refine (Filter.eventually_all_finset _).2 fun k hk => ?_
    have hck : Continuous fun t => ‖l ^ k * (p t).coeff k‖ := (continuous_const.mul (hpc k)).norm
    exact hck.continuousAt.eventually_lt continuousAt_const (hat k hk)
  have hu : Continuous fun t => ‖f.eval₂ (ev t) x₀‖ := (hcont f x₀).norm
  have hw : Continuous fun t => ‖l * f.derivative.eval₂ (ev t) x₀‖ ^ 2 :=
    ((continuous_const.mul (hcont _ x₀)).norm).pow 2
  have hw0 : 0 < ‖l * f.derivative.eval₂ (ev t₀) x₀‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (mul_ne_zero hN0 hf')) 2
  have E2 : ∀ᶠ t in 𝓝 t₀, ‖f.eval₂ (ev t) x₀‖ < ‖l * f.derivative.eval₂ (ev t) x₀‖ ^ 2 := by
    refine hu.continuousAt.eventually_lt hw.continuousAt ?_
    show ‖f.eval₂ (ev t₀) x₀‖ < ‖l * f.derivative.eval₂ (ev t₀) x₀‖ ^ 2
    rw [hf, norm_zero]
    exact hw0
  have hu' : Continuous fun t => ‖f.eval₂ (ev t) x₀‖ * ‖l‖ := hu.mul continuous_const
  have hw' : Continuous fun t => r * ‖l * f.derivative.eval₂ (ev t) x₀‖ ^ 2 :=
    continuous_const.mul hw
  have E3 : ∀ᶠ t in 𝓝 t₀,
      ‖f.eval₂ (ev t) x₀‖ * ‖l‖ < r * ‖l * f.derivative.eval₂ (ev t) x₀‖ ^ 2 := by
    refine hu'.continuousAt.eventually_lt hw'.continuousAt ?_
    show ‖f.eval₂ (ev t₀) x₀‖ * ‖l‖ < r * ‖l * f.derivative.eval₂ (ev t₀) x₀‖ ^ 2
    rw [hf, norm_zero, zero_mul]
    exact mul_pos hr hw0
  filter_upwards [E1, E2, E3] with t hE1 hE2 hE3
  obtain ⟨G, hG⟩ : ∃ G : K[X], G = (p t).comp (C l * X) := ⟨_, rfl⟩
  have hGc : ∀ k, ‖G.coeff k‖ ≤ 1 := by
    intro k
    rw [hG, comp_C_mul_X_coeff, mul_comm]
    by_cases hk : k ∈ Finset.range (f.natDegree + 1)
    · exact (hE1 k hk).le
    · rw [coeff_eq_zero_of_natDegree_lt, mul_zero, norm_zero]
      · exact zero_le_one
      · have := hpdeg t
        simp only [Finset.mem_range, not_lt] at hk
        omega
  have hG0 : G.eval 0 = f.eval₂ (ev t) x₀ := by
    rw [hG, eval_comp, hpeval]
    simp
  have hG1 : (derivative G).eval 0 = l * f.derivative.eval₂ (ev t) x₀ := by
    rw [hG, derivative_comp, eval_mul, eval_comp, derivative_C_mul_X, eval_C]
    simp [hpderiv]
  have hlt : ‖G.eval 0‖ < ‖(derivative G).eval 0‖ ^ 2 := by
    rw [hG0, hG1]
    exact hE2
  obtain ⟨y, hy, hyb⟩ := hH G 0 hGc (by simp) hlt
  refine ⟨x₀ + l * y, ?_, ?_⟩
  · rw [hG0, hG1, sub_zero] at hyb
    have hwpos : 0 < ‖l * f.derivative.eval₂ (ev t) x₀‖ ^ 2 :=
      lt_of_le_of_lt (norm_nonneg _) hE2
    rw [le_div_iff₀ hwpos] at hyb
    rw [add_sub_cancel_left, norm_mul]
    by_contra hge
    push_neg at hge
    have h1' := mul_le_mul_of_nonneg_right hge hwpos.le
    have h2' := mul_le_mul_of_nonneg_left hyb (norm_nonneg l)
    nlinarith
  · have hGy : G.eval y = (p t).eval (l * y) := by
      rw [hG, eval_comp]
      simp
    rw [← hpeval t (l * y), ← hGy]
    exact hy
end ModelDimension.Alg
