-- Prove2me | solution 1 for IncoherentPurity.Adaptive.haar_fluctuations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:53:02.960693+00:00
-- url     : https://prove2.me/submissions/208dcdcf-9b92-415a-a898-4b3b7628f4d8

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

def aux_hf_form {d : ℕ} (A : Op d) (v : Fin d → ℂ) : ℝ :=
  (∑ a, ∑ b, star (v a) * A a b * v b).re


/-! ### Combinatorics of `Σ_σ Σ_I [I = I ∘ σ] Π c_k(I_k)` -/
open Equiv in
section

def aux_hfB_S {d : ℕ} (r : ℕ) (c : Fin r → Fin d → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin r), ∑ I : Fin r → Fin d, if I = I ∘ σ then ∏ k, c k (I k) else 0

lemma aux_hfB_sum_cons {d r : ℕ} (F : (Fin (r+1) → Fin d) → ℝ) :
    ∑ I, F I = ∑ a : Fin d, ∑ J : Fin r → Fin d, F (Fin.cons a J) := by
  rw [← (Fin.consEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma aux_hfB_cond_zero {d r : ℕ} (σ : Perm (Fin r)) (a : Fin d) (J : Fin r → Fin d) :
    ((Fin.cons a J : Fin (r+1) → Fin d) = (Fin.cons a J : Fin (r+1) → Fin d) ∘
      Perm.decomposeFin.symm (0, σ)) ↔ J = J ∘ σ := by
  simp only [funext_iff, Fin.forall_fin_succ, Function.comp_apply,
    Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ, swap_self,
    Equiv.refl_apply, Fin.cons_zero, Fin.cons_succ, true_and]

lemma aux_hfB_cond_succ {d r : ℕ} (σ : Perm (Fin r)) (j : Fin r) (a : Fin d)
    (J : Fin r → Fin d) :
    ((Fin.cons a J : Fin (r+1) → Fin d) = (Fin.cons a J : Fin (r+1) → Fin d) ∘
      Perm.decomposeFin.symm (j.succ, σ)) ↔ (a = J j ∧ J = J ∘ σ) := by
  simp only [funext_iff, Fin.forall_fin_succ, Function.comp_apply,
    Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ,
    Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun x => ?_⟩
    have := h1 x
    by_cases hx : σ x = j
    · rw [hx, swap_apply_right, Fin.cons_zero] at this; rw [hx, this, h0]
    · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hx (Fin.succ_injective _ h)),
        Fin.cons_succ] at this
      exact this
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun x => ?_⟩
    by_cases hx : σ x = j
    · rw [hx, swap_apply_right, Fin.cons_zero, h1 x, hx, h0]
    · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hx (Fin.succ_injective _ h)),
        Fin.cons_succ]
      exact h1 x

lemma aux_hfB_S_succ {d : ℕ} (r : ℕ) (c : Fin (r+1) → Fin d → ℝ) :
    aux_hfB_S (r+1) c = (∑ i, c 0 i) * aux_hfB_S r (fun k => c k.succ) +
      ∑ j : Fin r, aux_hfB_S r (fun k i => c k.succ i * if k = j then c 0 i else 1) := by
  classical
  unfold aux_hfB_S
  rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_succ]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [aux_hfB_sum_cons, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [aux_hfB_cond_zero, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_ite,
      mul_zero]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
    conv_lhs => rw [aux_hfB_sum_cons, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [aux_hfB_cond_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ite_and]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    split_ifs <;> ring

lemma aux_hfB_S_zero {d : ℕ} (c : Fin 0 → Fin d → ℝ) : aux_hfB_S 0 c = 1 := by
  simp [aux_hfB_S]

lemma aux_hfB_S_two {d : ℕ} (c : Fin 2 → Fin d → ℝ) :
    aux_hfB_S 2 c = (∑ i, c 0 i) * (∑ i, c 1 i) + ∑ i, c 1 i * c 0 i := by
  simp [aux_hfB_S_succ, aux_hfB_S_zero]

lemma aux_hfB_S_three {d : ℕ} (l : Fin d → ℝ) :
    aux_hfB_S 3 (fun _ => l) = (∑ i, l i) ^ 3 + 3 * (∑ i, l i) * (∑ i, l i ^ 2)
      + 2 * ∑ i, l i ^ 3 := by
  simp [aux_hfB_S_succ, aux_hfB_S_zero, Fin.sum_univ_succ]
  ring_nf

lemma aux_hfB_S_mixed {d : ℕ} (l : Fin d → ℝ) :
    aux_hfB_S 3 ![l, l, fun i => l i ^ 2] = (∑ i, l i) ^ 2 * (∑ i, l i ^ 2)
      + (∑ i, l i ^ 2) ^ 2 + 2 * (∑ i, l i) * (∑ i, l i ^ 3) + 2 * ∑ i, l i ^ 4 := by
  simp [aux_hfB_S_succ, aux_hfB_S_zero]
  ring_nf

lemma aux_hfB_S_two' {d : ℕ} (l : Fin d → ℝ) :
    aux_hfB_S 2 (fun _ => l) = (∑ i, l i) ^ 2 + ∑ i, l i ^ 2 := by
  simp [aux_hfB_S_succ, aux_hfB_S_zero]
  ring_nf

lemma aux_hfB_S_four {d : ℕ} (l : Fin d → ℝ) :
    aux_hfB_S 4 (fun _ => l) = (∑ i, l i) ^ 4 + 6 * (∑ i, l i) ^ 2 * (∑ i, l i ^ 2)
      + 3 * (∑ i, l i ^ 2) ^ 2 + 8 * (∑ i, l i) * (∑ i, l i ^ 3) + 6 * ∑ i, l i ^ 4 := by
  simp [aux_hfB_S_succ, aux_hfB_S_zero, Fin.sum_univ_succ]
  ring_nf

end

/-! ### Analytic part -/

lemma aux_hfB_tp {d r : ℕ} (v : Fin d → ℂ) (I : Fin r → Fin d) :
    tensorPower (outer v) r I I = ((∏ k, ‖v (I k)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [tensorPower, outer, Complex.ofReal_prod, Complex.ofReal_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Complex.star_def, Complex.mul_conj']

lemma aux_hfB_pOp {d r : ℕ} (π : Equiv.Perm (Fin r)) (I J : Fin r → Fin d)
    [Decidable (I = J ∘ π.symm)] :
    permutationOp d r π I J = if I = J ∘ π.symm then 1 else 0 := by
  unfold permutationOp; congr

lemma aux_hfB_xmom {d : ℕ} (hd : 0 < d) (H : HaarBasis d) {r : ℕ} (I : Fin r → Fin d) :
    Integrable (fun v => ∏ k, ‖v (I k)‖ ^ 2) (pureHaar H) ∧
    ∫ v, ∏ k, ‖v (I k)‖ ^ 2 ∂pureHaar H =
      (∑ σ : Equiv.Perm (Fin r), if I = I ∘ σ then (1 : ℝ) else 0) /
        ∏ j : Fin r, ((d : ℝ) + j) := by
  classical
  obtain ⟨h1, h2⟩ := haar_moments hd H r
  constructor
  · have := (h1 I I).re
    simp only [aux_hfB_tp] at this
    exact this
  · have h3 := congrFun (congrFun h2 I) I
    simp only [Matrix.of_apply, aux_hfB_tp, integral_complex_ofReal, Matrix.smul_apply,
      Matrix.sum_apply] at h3
    have h4 : (∑ π : Equiv.Perm (Fin r), permutationOp d r π I I) =
        (((∑ σ : Equiv.Perm (Fin r), if I = I ∘ σ then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      push_cast
      rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r)))]
      refine Finset.sum_congr rfl fun π _ => ?_
      have hs : ((Equiv.inv (Equiv.Perm (Fin r))) π).symm = π := Equiv.ext fun _ => rfl
      rw [aux_hfB_pOp, hs]
      by_cases h : I = I ∘ ⇑π
      · rw [if_pos h, if_pos h, Complex.ofReal_one]
      · rw [if_neg h, if_neg h, Complex.ofReal_zero]
    rw [h4, Complex.real_smul] at h3
    have h5 := congrArg Complex.re h3
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at h5
    rw [h5]
    ring

lemma aux_hfB_cmom {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (r : ℕ) (c : Fin r → Fin d → ℝ) :
    ∫ v, ∏ k, (∑ i, c k i * ‖v i‖ ^ 2) ∂pureHaar H =
      aux_hfB_S r c / ∏ j : Fin r, ((d : ℝ) + j) := by
  classical
  have e : ∀ v : Fin d → ℂ, ∏ k, (∑ i, c k i * ‖v i‖ ^ 2) =
      ∑ I : Fin r → Fin d, (∏ k, c k (I k)) * ∏ k, ‖v (I k)‖ ^ 2 := by
    intro v
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
  simp_rw [e]
  rw [integral_finsetSum _ (fun I _ => ((aux_hfB_xmom hd H I).1.const_mul _))]
  simp only [integral_const_mul, (aux_hfB_xmom hd H _).2]
  unfold aux_hfB_S
  simp_rw [Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun I _ => ?_
  split_ifs <;> ring

/-! invariance -/

def aux_hfB_col {d : ℕ} (hd : 0 < d) (U : Unitary d) : Fin d → ℂ := fun i => U.val i ⟨0, hd⟩

lemma aux_hfB_pureHaar {d : ℕ} (hd : 0 < d) (H : HaarBasis d) :
    pureHaar H = H.law.map (aux_hfB_col hd) := by
  simp [pureHaar, hd]; rfl

lemma aux_hfB_col_cont {d : ℕ} (hd : 0 < d) : Continuous (aux_hfB_col hd) :=
  continuous_pi fun i => continuous_subtype_val.matrix_elem i _

lemma aux_hfB_invariant {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (W : Unitary d)
    (F : (Fin d → ℂ) → ℝ) (hF : Continuous F) :
    ∫ v, F (W.val *ᵥ v) ∂pureHaar H = ∫ v, F v ∂pureHaar H := by
  have hG : Continuous (fun v => F (W.val *ᵥ v)) :=
    hF.comp (continuous_const.matrix_mulVec continuous_id)
  rw [aux_hfB_pureHaar hd H,
    integral_map (aux_hfB_col_cont hd).measurable.aemeasurable hG.aestronglyMeasurable,
    integral_map (aux_hfB_col_cont hd).measurable.aemeasurable hF.aestronglyMeasurable]
  have h1 : ∀ U : Unitary d, W.val *ᵥ aux_hfB_col hd U = aux_hfB_col hd (W * U) := by
    intro U; funext i; simp [aux_hfB_col, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  simp_rw [h1]
  have hm : Continuous (fun V : Unitary d => W * V) := continuous_const.mul continuous_id
  conv_rhs => rw [← H.invariant W]
  exact (integral_map hm.measurable.aemeasurable
    ((hF.comp (aux_hfB_col_cont hd)).aestronglyMeasurable)).symm

/-! diagonalization -/

lemma aux_hfB_form_conj {d : ℕ} (U : Unitary d) (μ : Fin d → ℝ) (v : Fin d → ℂ) :
    aux_hf_form (U.val * diagonal (fun i => (μ i : ℂ)) * star U.val) v =
      ∑ i, μ i * ‖(star U.val *ᵥ v) i‖ ^ 2 := by
  unfold aux_hf_form
  set M := U.val * diagonal (fun i => (μ i : ℂ)) * star U.val
  have h1 : (∑ a, ∑ b, star (v a) * M a b * v b) = star v ⬝ᵥ (M *ᵥ v) := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have h2 : star v ᵥ* U.val = star (star U.val *ᵥ v) := by
    rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [h1]
  simp only [M]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, h2]
  set w := star U.val *ᵥ v
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : star (w i) * ((μ i : ℂ) * w i) = ((μ i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def]; push_cast; rw [← Complex.mul_conj']; ring
  rw [this, Complex.ofReal_re]

lemma aux_hfB_pow_conj {d : ℕ} (U : Unitary d) (μ : Fin d → ℝ) (k : ℕ) :
    (U.val * diagonal (fun i => (μ i : ℂ)) * star U.val) ^ k =
      U.val * diagonal (fun i => ((μ i ^ k : ℝ) : ℂ)) * star U.val := by
  have := map_pow (Unitary.conjStarAlgAut ℂ (Op d) U) (diagonal (fun i => (μ i : ℂ))) k
  simp only [Unitary.conjStarAlgAut_apply, diagonal_pow] at this
  have hfun : ((fun i => (μ i : ℂ)) ^ k) = fun i => ((μ i ^ k : ℝ) : ℂ) := by
    funext i; simp
  rw [← this, hfun]

lemma aux_hfB_trace_conj {d : ℕ} (U : Unitary d) (μ : Fin d → ℝ) :
    (U.val * diagonal (fun i => (μ i : ℂ)) * star U.val).trace.re = ∑ i, μ i := by
  rw [trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal, Complex.re_sum]
  simp

lemma aux_hfB_spectral {d : ℕ} {A : Op d} (hA : A.IsHermitian) :
    A = hA.eigenvectorUnitary.val * diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      star hA.eigenvectorUnitary.val := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

lemma aux_hfB_main {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (U : Unitary d) (r : ℕ)
    (c : Fin r → Fin d → ℝ) :
    ∫ v, ∏ k, (∑ i, c k i * ‖(star U.val *ᵥ v) i‖ ^ 2) ∂pureHaar H =
      aux_hfB_S r c / ∏ j : Fin r, ((d : ℝ) + j) := by
  have := aux_hfB_invariant hd H (star U) (fun v => ∏ k, (∑ i, c k i * ‖v i‖ ^ 2))
    (by fun_prop)
  simp only [Unitary.coe_star] at this
  rw [this, aux_hfB_cmom hd H r c]

theorem aux_hf_mom2_herm {m : ℕ} (hm : 0 < m) (H : HaarBasis m) (A : Op m)
    (hA : A.IsHermitian) :
    ∫ v, aux_hf_form A v ^ 2 ∂pureHaar H =
      ((A.trace.re) ^ 2 + (A * A).trace.re) / ((m : ℝ) * ((m : ℝ) + 1)) := by
  set U := hA.eigenvectorUnitary
  set l := hA.eigenvalues
  have hAe := aux_hfB_spectral hA
  have hf : ∀ v, aux_hf_form A v = ∑ i, l i * ‖(star U.val *ᵥ v) i‖ ^ 2 := by
    intro v; rw [hAe, aux_hfB_form_conj]
  have ht1 : A.trace.re = ∑ i, l i := by rw [hAe, aux_hfB_trace_conj]
  have ht2 : (A * A).trace.re = ∑ i, l i ^ 2 := by
    rw [← sq, hAe, aux_hfB_pow_conj, aux_hfB_trace_conj]
  have := aux_hfB_main hm H U 2 (fun _ => l)
  simp only [Fin.prod_const] at this
  simp_rw [hf]
  rw [this, aux_hfB_S_two', ht1, ht2]
  simp [Fin.prod_univ_two]

theorem aux_hf_mom_rho {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
    (∫ v, aux_hf_form ρ.val v ^ 2 ∂pureHaar H =
      (1 + powerSum ρ.val 2) / ((d : ℝ) * ((d : ℝ) + 1))) ∧
    (∫ v, aux_hf_form ρ.val v ^ 3 ∂pureHaar H =
      (1 + 3 * powerSum ρ.val 2 + 2 * powerSum ρ.val 3) /
        ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2))) ∧
    (∫ v, aux_hf_form ρ.val v ^ 4 ∂pureHaar H =
      (1 + 6 * powerSum ρ.val 2 + 3 * powerSum ρ.val 2 ^ 2 + 8 * powerSum ρ.val 3 +
        6 * powerSum ρ.val 4) / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3))) ∧
    (∫ v, aux_hf_form ρ.val v ^ 2 * aux_hf_form (ρ.val * ρ.val) v ∂pureHaar H =
      (powerSum ρ.val 2 + powerSum ρ.val 2 ^ 2 + 2 * powerSum ρ.val 3 + 2 * powerSum ρ.val 4) /
        ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2))) := by
  have hA : ρ.val.IsHermitian := ρ.2.1.isHermitian
  set U := hA.eigenvectorUnitary
  set l := hA.eigenvalues
  have hAe := aux_hfB_spectral hA
  have hf : ∀ v, aux_hf_form ρ.val v = ∑ i, l i * ‖(star U.val *ᵥ v) i‖ ^ 2 := by
    intro v; rw [hAe, aux_hfB_form_conj]
  have hf2 : ∀ v, aux_hf_form (ρ.val * ρ.val) v =
      ∑ i, (fun i => l i ^ 2) i * ‖(star U.val *ᵥ v) i‖ ^ 2 := by
    intro v; rw [← sq, hAe, aux_hfB_pow_conj, aux_hfB_form_conj]
  have hp : ∀ k, powerSum ρ.val k = ∑ i, l i ^ k := by
    intro k; unfold powerSum; rw [hAe, aux_hfB_pow_conj, aux_hfB_trace_conj]
  have h1 : ∑ i, l i = 1 := by
    have := hp 1
    simp only [pow_one] at this
    rw [← this, powerSum, pow_one, ρ.2.2, Complex.one_re]
  simp only [hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := aux_hfB_main hd H U 2 (fun _ => l)
    simp only [Fin.prod_const] at this
    simp_rw [hf]
    rw [this, aux_hfB_S_two', h1]
    simp [Fin.prod_univ_two]
  · have := aux_hfB_main hd H U 3 (fun _ => l)
    simp only [Fin.prod_const] at this
    simp_rw [hf]
    rw [this, aux_hfB_S_three, h1]
    simp [Fin.prod_univ_three]
  · have := aux_hfB_main hd H U 4 (fun _ => l)
    simp only [Fin.prod_const] at this
    simp_rw [hf]
    rw [this, aux_hfB_S_four, h1]
    simp [Fin.prod_univ_four]
  · have := aux_hfB_main hd H U 3 ![l, l, fun i => l i ^ 2]
    simp only [Fin.prod_univ_three] at this
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at this
    simp_rw [hf, hf2]
    rw [show (fun v : Fin d → ℂ => (∑ i, l i * ‖(star U.val *ᵥ v) i‖ ^ 2) ^ 2 *
        ∑ i, l i ^ 2 * ‖(star U.val *ᵥ v) i‖ ^ 2) = fun v =>
        (∑ i, l i * ‖(star U.val *ᵥ v) i‖ ^ 2) * (∑ i, l i * ‖(star U.val *ᵥ v) i‖ ^ 2) *
        ∑ i, l i ^ 2 * ‖(star U.val *ᵥ v) i‖ ^ 2 by funext v; ring]
    rw [this, aux_hfB_S_mixed, h1]
    simp



instance aux_hf_scU (d : ℕ) : SecondCountableTopology (Unitary d) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _


theorem aux_hfA_unitary_compact (d : ℕ) : CompactSpace (Unitary d) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hcl : IsClosed (unitaryGroup (Fin d) ℂ : Set (Op d)) := isClosed_unitary
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.pi Set.univ
      (fun _ : Fin d => Metric.closedBall (0:ℂ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  refine hK.of_isClosed_subset hcl ?_
  intro U hU i _ j _
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary hU i j

instance aux_hfA_compactSpace (d : ℕ) : CompactSpace (Unitary d) := aux_hfA_unitary_compact d

theorem aux_hf_exists_haar (m : ℕ) : Nonempty (HaarBasis m) := by
  let K₀ : TopologicalSpace.PositiveCompacts (Unitary m) := ⊤
  let μ : Measure (Unitary m) := Measure.haarMeasure K₀
  have h1 : μ Set.univ = 1 := by
    have := Measure.haarMeasure_self (K₀ := K₀)
    simpa [K₀] using this
  refine ⟨⟨μ, ⟨h1⟩, fun U => ?_⟩⟩
  exact Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := μ) U

theorem aux_hfA_eq_of_leftinv {d : ℕ} (μ ν : Measure (Unitary d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulLeftInvariant ν] : μ = ν := by
  have hμ := Measure.isMulInvariant_eq_smul_of_compactSpace μ (Measure.haar (G := Unitary d))
  have hν := Measure.isMulInvariant_eq_smul_of_compactSpace ν (Measure.haar (G := Unitary d))
  have e1 := congrArg (fun κ : Measure (Unitary d) => κ Set.univ) hμ
  have e2 := congrArg (fun κ : Measure (Unitary d) => κ Set.univ) hν
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e1 e2
  have hfin : Measure.haar (G := Unitary d) Set.univ ≠ ⊤ := measure_ne_top _ _
  have hpos : Measure.haar (G := Unitary d) Set.univ ≠ 0 := by simpa using (Measure.haar (G := Unitary d)).measure_univ_pos.mpr (NeZero.ne _) |>.ne'
  have : (Measure.haarScalarFactor μ Measure.haar : ENNReal)
      = (Measure.haarScalarFactor ν Measure.haar : ENNReal) := by
    rw [← ENNReal.mul_left_inj hpos hfin, ← e1, ← e2]
  rw [hμ, hν]
  ext s hs
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, this]

theorem aux_hf_right_inv {d : ℕ} (H : HaarBasis d) (W : Unitary d) :
    H.law.map (fun U => U * W) = H.law := by
  have := H.probability
  have : Measure.IsMulLeftInvariant H.law := ⟨fun g => H.invariant g⟩
  have hmeas : Measurable (fun U : Unitary d => U * W) := measurable_mul_const W
  have : IsProbabilityMeasure (H.law.map (fun U => U * W)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have : Measure.IsMulLeftInvariant (H.law.map (fun U => U * W)) := by
    refine ⟨fun g => ?_⟩
    rw [Measure.map_map (measurable_const_mul g) hmeas]
    have : (fun x : Unitary d => g * x) ∘ (fun U => U * W)
        = (fun U => U * W) ∘ (fun x : Unitary d => g * x) := by
      funext x; simp [mul_assoc]
    rw [this, ← Measure.map_map hmeas (measurable_const_mul g), H.invariant g]
  exact aux_hfA_eq_of_leftinv _ _


def aux_hf_col {d : ℕ} (U : Unitary d) (i : Fin d) : Fin d → ℂ := fun a => U.val a i

theorem aux_hf_form_col {d : ℕ} (A : Op d) (U : Unitary d) (i : Fin d) :
    aux_hf_form A (aux_hf_col U i) = ((star U.val * A * U.val) i i).re := by
  simp only [aux_hf_form, aux_hf_col, Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem aux_hf_bp {d : ℕ} (A : Op d) (U : Unitary d) (i : Fin d) :
    basisProb A U i = aux_hf_form A (aux_hf_col U i) := by
  rw [aux_hf_form_col]; rfl

theorem aux_hf_form_cont {d : ℕ} (A : Op d) (i : Fin d) :
    Continuous (fun U : Unitary d => aux_hf_form A (aux_hf_col U i)) := by
  unfold aux_hf_form aux_hf_col
  have h : ∀ a b : Fin d, Continuous (fun U : Unitary d => U.val a b) :=
    fun a b => continuous_subtype_val.matrix_elem a b
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => continuous_finsetSum _
    fun b _ => ((continuous_star.comp (h a i)).mul continuous_const).mul (h b i))

theorem aux_hf_integrable {d : ℕ} (H : HaarBasis d) (f : Unitary d → ℝ) (hf : Continuous f) :
    Integrable f H.law := by
  have := H.probability
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem aux_hf_rinv_int {d : ℕ} (H : HaarBasis d) (W : Unitary d) (f : Unitary d → ℝ)
    (hf : Continuous f) : ∫ U, f (U * W) ∂H.law = ∫ U, f U ∂H.law := by
  conv_rhs => rw [← aux_hf_right_inv H W]
  have hm : Continuous (fun V : Unitary d => V * W) := continuous_id.mul continuous_const
  rw [integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]

/-- permutation unitary: `(U * P σ)` has columns `col U (σ i)` -/
def aux_hf_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) : Unitary d :=
  ⟨Matrix.of fun j i => if σ i = j then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i i'
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases h : i = i'
      · subst h; simp
      · have : σ i' ≠ σ i := fun e => h (σ.injective e).symm
        simp [h, this]
    · intro b _ hb; simp [Ne.symm hb]
    · simp⟩

theorem aux_hf_col_perm {d : ℕ} (U : Unitary d) (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    aux_hf_col (U * aux_hf_perm σ) i = aux_hf_col U (σ i) := by
  funext a
  show (U.val * (aux_hf_perm σ).val) a i = U.val a (σ i)
  simp only [aux_hf_perm, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem aux_hf_swap_int {d : ℕ} (H : HaarBasis d) (σ : Equiv.Perm (Fin d))
    (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) (ρ : Op d) :
    ∫ U, f (fun i => aux_hf_form ρ (aux_hf_col U (σ i))) ∂H.law =
      ∫ U, f (fun i => aux_hf_form ρ (aux_hf_col U i)) ∂H.law := by
  have hc : Continuous (fun U : Unitary d => f (fun i => aux_hf_form ρ (aux_hf_col U i))) :=
    hf.comp (continuous_pi fun i => aux_hf_form_cont ρ i)
  rw [← aux_hf_rinv_int H (aux_hf_perm σ) _ hc]
  simp only [aux_hf_col_perm]

theorem aux_hf_mu {m : ℕ} (H : HaarBasis (m+1)) (ρ : Op (m+1)) (k : ℕ) :
    mu H ρ k = ((m:ℝ)+1) * ∫ U, aux_hf_form ρ (aux_hf_col U 0) ^ k ∂H.law := by
  unfold mu Q
  simp only [aux_hf_bp]
  rw [integral_finsetSum _ (fun i _ => aux_hf_integrable H
    (fun U => aux_hf_form ρ (aux_hf_col U i) ^ k) ((aux_hf_form_cont ρ i).pow k))]
  have h : ∀ i : Fin (m+1), ∫ U, aux_hf_form ρ (aux_hf_col U i) ^ k ∂H.law =
      ∫ U, aux_hf_form ρ (aux_hf_col U 0) ^ k ∂H.law := by
    intro i
    have := aux_hf_swap_int H (Equiv.swap 0 i) (fun x => x 0 ^ k) (by fun_prop) ρ
    simpa using this
  simp [h]

theorem aux_hf_mu22 {m : ℕ} (H : HaarBasis (m+1)) (ρ : Op (m+1)) :
    mu22 H ρ = ((m:ℝ)+1) * (∫ U, aux_hf_form ρ (aux_hf_col U 0) ^ 4 ∂H.law +
      ∑ k : Fin m, ∫ U, aux_hf_form ρ (aux_hf_col U 0) ^ 2 *
        aux_hf_form ρ (aux_hf_col U (Fin.succ ⟨0, k.pos⟩)) ^ 2 ∂H.law) := by
  set q : Unitary (m+1) → Fin (m+1) → ℝ := fun U i => aux_hf_form ρ (aux_hf_col U i) with hq
  have hqc : ∀ i, Continuous (fun U => q U i) := fun i => aux_hf_form_cont ρ i
  unfold mu22 Q
  simp only [aux_hf_bp]
  change ∫ U, (∑ i, q U i ^ 2) ^ 2 ∂H.law = _
  have e1 : ∀ U, (∑ i, q U i ^ 2) ^ 2 = ∑ i, q U i ^ 2 * ∑ j, q U j ^ 2 := by
    intro U; rw [sq, Finset.sum_mul]
  simp_rw [e1]
  rw [integral_finsetSum _ (fun i _ => aux_hf_integrable H (fun U => q U i ^ 2 * ∑ j, q U j ^ 2)
    (((hqc i).pow 2).mul (continuous_finsetSum _ fun j _ => (hqc j).pow 2)))]
  have h1 : ∀ i, ∫ U, q U i ^ 2 * ∑ j, q U j ^ 2 ∂H.law =
      ∫ U, q U 0 ^ 2 * ∑ j, q U j ^ 2 ∂H.law := by
    intro i
    have := aux_hf_swap_int H (Equiv.swap 0 i) (fun x => x 0 ^ 2 * ∑ j, x j ^ 2) (by fun_prop) ρ
    simp only at this
    rw [← this]
    congr 1; funext U
    congr 1
    · simp [q]
      exact (Equiv.sum_comp (Equiv.swap 0 i) (fun j => q U j ^ 2)).symm
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  congr 1
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => aux_hf_integrable H (fun U => q U 0 ^ 2 * q U j ^ 2)
    (((hqc 0).pow 2).mul ((hqc j).pow 2)))]
  rw [Fin.sum_univ_succ]
  congr 1
  · congr 1; funext U; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    have := aux_hf_swap_int H (Equiv.swap (Fin.succ ⟨0, k.pos⟩) k.succ)
      (fun x => x 0 ^ 2 * x (Fin.succ ⟨0, k.pos⟩) ^ 2) (by fun_prop) ρ
    simp only at this
    rw [← this, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm,
      Equiv.swap_apply_left]

def aux_hf_blockM {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ) : Op (m+1) :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun i' => Fin.cases 0 (fun j' => V i' j') j) i

theorem aux_hf_blockM_mem {m : ℕ} (V : Unitary m) : aux_hf_blockM V.val ∈ Unitary (m+1) := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hV := Matrix.mem_unitaryGroup_iff'.mp V.2
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [aux_hf_blockM, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  all_goals first
    | exact (Fin.succ_ne_zero _).symm
    | (rename_i a b
       have := congrFun (congrFun hV a) b
       simpa [Matrix.mul_apply, Matrix.one_apply] using this)

def aux_hf_block {m : ℕ} (V : Unitary m) : Unitary (m+1) := ⟨aux_hf_blockM V.val, aux_hf_blockM_mem V⟩

theorem aux_hf_block_cont {m : ℕ} : Continuous (fun V : Unitary m => aux_hf_block V) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [aux_hf_blockM, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_subtype_val.matrix_elem i j

theorem aux_hf_col_block0 {m : ℕ} (U : Unitary (m+1)) (V : Unitary m) :
    aux_hf_col (U * aux_hf_block V) 0 = aux_hf_col U 0 := by
  funext a
  show (U.val * aux_hf_blockM V.val) a 0 = U.val a 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ, aux_hf_blockM]

theorem aux_hf_col_block1 {m : ℕ} (U : Unitary (m+1)) (V : Unitary m) (j : Fin m) :
    aux_hf_col (U * aux_hf_block V) j.succ =
      (U.val.submatrix id Fin.succ) *ᵥ (aux_hf_col V j) := by
  funext a
  show (U.val * aux_hf_blockM V.val) a j.succ = _
  simp [Matrix.mul_apply, Fin.sum_univ_succ, aux_hf_blockM, Matrix.mulVec, dotProduct, aux_hf_col]

theorem aux_hf_form_eq {d : ℕ} (A : Op d) (v : Fin d → ℂ) :
    aux_hf_form A v = (star v ⬝ᵥ (A *ᵥ v)).re := by
  simp only [aux_hf_form, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc]

theorem aux_hf_form_mulVec {d m : ℕ} (A : Op d) (N : Matrix (Fin d) (Fin m) ℂ) (y : Fin m → ℂ) :
    aux_hf_form A (N *ᵥ y) = aux_hf_form (Nᴴ * A * N) y := by
  rw [aux_hf_form_eq, aux_hf_form_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]




theorem aux_hf_pureHaar {m : ℕ} (hm : 0 < m) (H : HaarBasis m) :
    pureHaar H = H.law.map (fun U => aux_hf_col U ⟨0, hm⟩) := by
  simp [pureHaar, hm]; rfl

theorem aux_hf_pureHaar_int {m : ℕ} (hm : 0 < m) (H : HaarBasis m) (f : (Fin m → ℂ) → ℝ)
    (hf : Continuous f) :
    ∫ v, f v ∂pureHaar H = ∫ U, f (aux_hf_col U ⟨0, hm⟩) ∂H.law := by
  have hc : Continuous (fun U : Unitary m => aux_hf_col U ⟨0, hm⟩) :=
    continuous_pi fun i => continuous_subtype_val.matrix_elem i _
  rw [aux_hf_pureHaar hm H, integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable]

theorem aux_hf_sub_eq {m : ℕ} (A : Op (m+1)) (U : Unitary (m+1)) :
    (U.val.submatrix id Fin.succ)ᴴ * A * (U.val.submatrix id Fin.succ) =
      (star U.val * A * U.val).submatrix Fin.succ Fin.succ := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_apply]

theorem aux_hf_cond {m : ℕ} (hm : 0 < m) (H : HaarBasis (m+1)) (ρ : Op (m+1))
    (hρ : ρ.IsHermitian) :
    ∫ U, aux_hf_form ρ (aux_hf_col U 0) ^ 2 *
        aux_hf_form ρ (aux_hf_col U (Fin.succ ⟨0, hm⟩)) ^ 2 ∂H.law =
      ∫ U, aux_hf_form ρ (aux_hf_col U 0) ^ 2 *
        ((((star U.val * ρ * U.val).submatrix Fin.succ Fin.succ).trace.re ^ 2 +
          ((star U.val * ρ * U.val).submatrix Fin.succ Fin.succ *
            (star U.val * ρ * U.val).submatrix Fin.succ Fin.succ).trace.re) /
          ((m : ℝ) * ((m : ℝ) + 1))) ∂H.law := by
  obtain ⟨K⟩ := aux_hf_exists_haar m
  have := K.probability
  have := H.probability
  set F : Unitary (m+1) → ℝ := fun U => aux_hf_form ρ (aux_hf_col U 0) ^ 2 *
        aux_hf_form ρ (aux_hf_col U (Fin.succ ⟨0, hm⟩)) ^ 2 with hF
  have hFc : Continuous F := ((aux_hf_form_cont ρ 0).pow 2).mul ((aux_hf_form_cont ρ _).pow 2)
  have step1 : ∫ U, F U ∂H.law = ∫ V, ∫ U, F (U * aux_hf_block V) ∂H.law ∂K.law := by
    have : ∀ V : Unitary m, ∫ U, F (U * aux_hf_block V) ∂H.law = ∫ U, F U ∂H.law :=
      fun V => aux_hf_rinv_int H _ F hFc
    simp only [this, integral_const, probReal_univ, one_smul]
  have hint : Integrable (Function.uncurry fun (V : Unitary m) (U : Unitary (m+1)) =>
      F (U * aux_hf_block V)) (K.law.prod H.law) := by
    have hc : Continuous (Function.uncurry fun (V : Unitary m) (U : Unitary (m+1)) =>
        F (U * aux_hf_block V)) :=
      hFc.comp (continuous_snd.mul (aux_hf_block_cont.comp continuous_fst))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [step1, integral_integral_swap hint]
  congr 1
  funext U
  set σ := (star U.val * ρ * U.val).submatrix Fin.succ Fin.succ with hσ
  have hσH : σ.IsHermitian := by
    have h1 : (star U.val * ρ * U.val).IsHermitian := by
      have := Matrix.isHermitian_conjTranspose_mul_mul (U.val) hρ
      simpa [Matrix.star_eq_conjTranspose] using this
    exact h1.submatrix Fin.succ
  have hpt : ∀ V : Unitary m, F (U * aux_hf_block V) =
      aux_hf_form ρ (aux_hf_col U 0) ^ 2 * aux_hf_form σ (aux_hf_col V ⟨0, hm⟩) ^ 2 := by
    intro V
    simp only [hF, aux_hf_col_block0, aux_hf_col_block1, aux_hf_form_mulVec, aux_hf_sub_eq, hσ]
  simp_rw [hpt]
  rw [integral_const_mul, ← aux_hf_pureHaar_int hm K (fun v => aux_hf_form σ v ^ 2),
    aux_hf_mom2_herm hm K σ hσH]
  · unfold aux_hf_form; fun_prop

theorem aux_hf_traces {m : ℕ} (U : Unitary (m+1)) (ρ : Op (m+1)) (hρ : ρ.IsHermitian) :
    ((star U.val * ρ * U.val).submatrix Fin.succ Fin.succ).trace.re =
        ρ.trace.re - aux_hf_form ρ (aux_hf_col U 0) ∧
    ((star U.val * ρ * U.val).submatrix Fin.succ Fin.succ *
        (star U.val * ρ * U.val).submatrix Fin.succ Fin.succ).trace.re =
      (ρ * ρ).trace.re - 2 * aux_hf_form (ρ * ρ) (aux_hf_col U 0) +
        aux_hf_form ρ (aux_hf_col U 0) ^ 2 := by
  set M := star U.val * ρ * U.val with hM
  have hU : U.val * star U.val = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have htr : M.trace = ρ.trace := by
    rw [hM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hMM : M * M = star U.val * (ρ * ρ) * U.val := by
    rw [hM]
    calc star U.val * ρ * U.val * (star U.val * ρ * U.val)
        = star U.val * ρ * (U.val * star U.val) * ρ * U.val := by noncomm_ring
      _ = star U.val * (ρ * ρ) * U.val := by rw [hU]; noncomm_ring
  have htr2 : (M * M).trace = (ρ * ρ).trace := by
    rw [hMM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hq : aux_hf_form ρ (aux_hf_col U 0) = (M 0 0).re := by rw [aux_hf_form_col]
  have hr : aux_hf_form (ρ * ρ) (aux_hf_col U 0) = ((M * M) 0 0).re := by
    rw [aux_hf_form_col, hMM]
  have hMH : M.IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_mul (U.val) hρ
    simpa [Matrix.star_eq_conjTranspose, hM] using this
  have him : (M 0 0).im = 0 := by
    have := hMH.apply 0 0
    have h2 := congrArg Complex.im this
    simp at h2
    linarith
  constructor
  · rw [hq, ← htr]
    simp [Matrix.trace, Fin.sum_univ_succ]
  · rw [hq, hr, ← htr2]
    have e1 : (M * M).trace = M 0 0 * M 0 0 + ∑ k : Fin m, M 0 k.succ * M k.succ 0 +
        ∑ j : Fin m, (M j.succ 0 * M 0 j.succ + ∑ k : Fin m, M j.succ k.succ * M k.succ j.succ) := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
    have e2 : (M * M) 0 0 = M 0 0 * M 0 0 + ∑ k : Fin m, M 0 k.succ * M k.succ 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
    have e3 : (M.submatrix Fin.succ Fin.succ * M.submatrix Fin.succ Fin.succ).trace =
        ∑ j : Fin m, ∑ k : Fin m, M j.succ k.succ * M k.succ j.succ := by
      simp [Matrix.trace, Matrix.mul_apply]
    have e4 : ∑ j : Fin m, M j.succ 0 * M 0 j.succ = ∑ k : Fin m, M 0 k.succ * M k.succ 0 := by
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have key : (M.submatrix Fin.succ Fin.succ * M.submatrix Fin.succ Fin.succ).trace =
        (M * M).trace - 2 * (M * M) 0 0 + M 0 0 * M 0 0 := by
      rw [e1, e2, e3, Finset.sum_add_distrib, e4]; ring
    rw [key]
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re, him]
    ring
theorem aux_hf_powersums {d : ℕ} (hd : 0 < d) (ρ : Op d) (htr : ρ.trace = 1) :
    powerSum ρ 2 = 1 / (d:ℝ) + powerSum (centered ρ) 2 ∧
    powerSum ρ 3 = 1 / (d:ℝ)^2 + 3 * powerSum (centered ρ) 2 / d + powerSum (centered ρ) 3 ∧
    powerSum ρ 4 = 1 / (d:ℝ)^3 + 6 * powerSum (centered ρ) 2 / (d:ℝ)^2 +
      4 * powerSum (centered ρ) 3 / d + powerSum (centered ρ) 4 := by
  set c : ℝ := 1 / (d:ℝ) with hc
  set Δ := centered ρ with hΔ
  have hρ : ρ = Δ + c • (1 : Op d) := by rw [hΔ, centered]; abel
  have hdpos : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have htrΔ : Δ.trace = 0 := by
    rw [hΔ, centered, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, htr]
    simp [hc, Complex.ext_iff, hdpos]
  have hcd : c * d = 1 := by rw [hc]; field_simp
  unfold powerSum
  simp only [pow_succ, pow_zero, Matrix.one_mul]
  rw [hρ]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, Matrix.mul_assoc, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, htrΔ,
    Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    smul_zero, Complex.natCast_re, Complex.natCast_im]
  simp only [Fintype.card_fin, Complex.zero_re, hc]
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp; ring



theorem aux_hf_form_cont' {d : ℕ} (A : Op d) : Continuous (fun v : Fin d → ℂ => aux_hf_form A v) := by
  unfold aux_hf_form; fun_prop

theorem aux_hf_mid {m : ℕ} (H : HaarBasis (m+1)) (ρ : Op (m+1)) (P c : ℝ) :
    ∫ U, aux_hf_form ρ (aux_hf_col U 0) ^ 2 *
        (((1 - aux_hf_form ρ (aux_hf_col U 0)) ^ 2 + (P - 2 * aux_hf_form (ρ * ρ) (aux_hf_col U 0) +
          aux_hf_form ρ (aux_hf_col U 0) ^ 2)) / c) ∂H.law =
      ((1 + P) * ∫ U, aux_hf_form ρ (aux_hf_col U 0) ^ 2 ∂H.law
        - 2 * ∫ U, aux_hf_form ρ (aux_hf_col U 0) ^ 3 ∂H.law
        + 2 * ∫ U, aux_hf_form ρ (aux_hf_col U 0) ^ 4 ∂H.law
        - 2 * ∫ U, aux_hf_form ρ (aux_hf_col U 0) ^ 2 * aux_hf_form (ρ * ρ) (aux_hf_col U 0) ∂H.law)
        / c := by
  set a := fun U : Unitary (m+1) => aux_hf_form ρ (aux_hf_col U 0) with ha
  set r := fun U : Unitary (m+1) => aux_hf_form (ρ * ρ) (aux_hf_col U 0) with hr
  have hac : Continuous a := aux_hf_form_cont ρ 0
  have hrc : Continuous r := aux_hf_form_cont (ρ * ρ) 0
  have hi : ∀ f : Unitary (m+1) → ℝ, Continuous f → Integrable f H.law :=
    fun f hf => aux_hf_integrable H f hf
  have hpt : ∀ U, a U ^ 2 * (((1 - a U) ^ 2 + (P - 2 * r U + a U ^ 2)) / c) =
      ((1 + P) * a U ^ 2 - 2 * a U ^ 3 + 2 * a U ^ 4 - 2 * (a U ^ 2 * r U)) / c := by
    intro U; ring
  change ∫ U, a U ^ 2 * (((1 - a U) ^ 2 + (P - 2 * r U + a U ^ 2)) / c) ∂H.law =
    ((1 + P) * ∫ U, a U ^ 2 ∂H.law - 2 * ∫ U, a U ^ 3 ∂H.law + 2 * ∫ U, a U ^ 4 ∂H.law
      - 2 * ∫ U, a U ^ 2 * r U ∂H.law) / c
  simp_rw [hpt]
  rw [integral_div, integral_sub, integral_add, integral_sub, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  all_goals first
    | exact hi _ (by fun_prop)

theorem aux_hf_term {m : ℕ} (hm : 0 < m) (H : HaarBasis (m+1)) (ρ : State (m+1)) (k : Fin m) :
    ∫ U, aux_hf_form ρ.val (aux_hf_col U 0) ^ 2 *
        aux_hf_form ρ.val (aux_hf_col U (Fin.succ ⟨0, k.pos⟩)) ^ 2 ∂H.law =
      ((1 + powerSum ρ.val 2) * ∫ U, aux_hf_form ρ.val (aux_hf_col U 0) ^ 2 ∂H.law
        - 2 * ∫ U, aux_hf_form ρ.val (aux_hf_col U 0) ^ 3 ∂H.law
        + 2 * ∫ U, aux_hf_form ρ.val (aux_hf_col U 0) ^ 4 ∂H.law
        - 2 * ∫ U, aux_hf_form ρ.val (aux_hf_col U 0) ^ 2 *
            aux_hf_form (ρ.val * ρ.val) (aux_hf_col U 0) ∂H.law)
        / ((m : ℝ) * ((m : ℝ) + 1)) := by
  have hρH : ρ.val.IsHermitian := ρ.2.1.isHermitian
  have htr : ρ.val.trace = 1 := ρ.2.2
  rw [aux_hf_cond k.pos H ρ.val hρH, ← aux_hf_mid H ρ.val (powerSum ρ.val 2)]
  congr 1; funext U
  obtain ⟨h1, h2⟩ := aux_hf_traces U ρ.val hρH
  rw [h1, h2, htr]
  simp [powerSum, pow_two]

theorem aux_hf_centered_one (ρ : State 1) : centered ρ.val = 0 := by
  have htr : ρ.val.trace = 1 := ρ.2.2
  have h00 : ρ.val 0 0 = 1 := by simpa [Matrix.trace] using htr
  ext i j
  fin_cases i; fin_cases j
  simp [centered, h00]

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
  MemLp (fun U => Q ρ.val U 2) 2 H.law ∧ Integrable (fun U => Q ρ.val U 3) H.law ∧
  mu22 H ρ.val - (mu H ρ.val 2)^2 =
    2 * ((d : ℝ)*((d : ℝ)+1)*powerSum (centered ρ.val) 4 +
      ((d : ℝ)^2+3*d+3)*(excess ρ.val)^2) /
      ((d : ℝ)*((d : ℝ)+1)^2*((d : ℝ)+2)*((d : ℝ)+3)) ∧
  mu H ρ.val 3 - mu22 H ρ.val =
    (2*(d : ℝ)*((d : ℝ)+3)*powerSum (centered ρ.val) 3 -
      2*(d : ℝ)*powerSum (centered ρ.val) 4 -
      ((d : ℝ)^2+6*d+6)*(excess ρ.val)^2 + ((d : ℝ)^2+5*d+6)*excess ρ.val) /
      ((d : ℝ)*((d : ℝ)+1)*((d : ℝ)+2)*((d : ℝ)+3)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hQ : ∀ k, Continuous (fun U => Q ρ.val U k) := by
    intro k; unfold Q; simp only [aux_hf_bp]
    exact continuous_finsetSum _ fun i _ => (aux_hf_form_cont _ i).pow k
  refine ⟨(memLp_two_iff_integrable_sq (hQ 2).aestronglyMeasurable).mpr
    (aux_hf_integrable H _ ((hQ 2).pow 2)), aux_hf_integrable H _ (hQ 3), ?_⟩
  obtain ⟨M2, M3, M4, M21⟩ := aux_hf_mom_rho (Nat.succ_pos m) H ρ
  have conv : ∀ f : (Fin (m+1) → ℂ) → ℝ, Continuous f →
      ∫ v, f v ∂pureHaar H = ∫ U, f (aux_hf_col U 0) ∂H.law :=
    fun f hf => aux_hf_pureHaar_int (Nat.succ_pos m) H f hf
  have hfc := aux_hf_form_cont' ρ.val
  have hfc2 := aux_hf_form_cont' (ρ.val * ρ.val)
  rw [conv (fun v => aux_hf_form ρ.val v ^ 2) (hfc.pow 2)] at M2
  rw [conv (fun v => aux_hf_form ρ.val v ^ 3) (hfc.pow 3)] at M3
  rw [conv (fun v => aux_hf_form ρ.val v ^ 4) (hfc.pow 4)] at M4
  rw [conv (fun v => aux_hf_form ρ.val v ^ 2 * aux_hf_form (ρ.val * ρ.val) v)
    ((hfc.pow 2).mul hfc2)] at M21
  simp only [Nat.succ_eq_add_one] at M2 M3 M4 M21
  have hmu2 := aux_hf_mu H ρ.val 2
  have hmu3 := aux_hf_mu H ρ.val 3
  have hmu22 := aux_hf_mu22 H ρ.val
  obtain ⟨P2, P3, P4⟩ := aux_hf_powersums (Nat.succ_pos m) ρ.val ρ.2.2
  rw [excess]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hmu22
    have hc := aux_hf_centered_one ρ
    have hz : ∀ k : ℕ, k ≠ 0 → powerSum (centered ρ.val) k = 0 := by
      intro k hk; simp [powerSum, hc, zero_pow hk]
    simp only [hz 2 (by norm_num), hz 3 (by norm_num), hz 4 (by norm_num)] at P2 P3 P4 ⊢
    rw [hmu22, hmu2, hmu3, M2, M3, M4, P2, P3, P4]
    norm_num
  · rw [Finset.sum_congr rfl (fun k _ => aux_hf_term hm H ρ k)] at hmu22
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmu22
    rw [hmu22, hmu2, hmu3]
    simp only [M2, M3, M4, M21]
    rw [P2, P3, P4]
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    push_cast
    constructor
    · field_simp
      ring
    · field_simp
      ring
