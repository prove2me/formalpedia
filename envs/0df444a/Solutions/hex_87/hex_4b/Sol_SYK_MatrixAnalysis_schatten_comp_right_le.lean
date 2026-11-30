-- Prove2me | solution 1 for SYK.MatrixAnalysis.schatten_comp_right_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:37:35.243167+00:00
-- url     : https://prove2.me/submissions/449685d6-8633-4af3-8729-1ad316235278

module
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
section
public section
set_option autoImplicit false
noncomputable section
namespace SYK.MatrixAnalysis
section InfrastructureA
open scoped InnerProductSpace
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
omit [FiniteDimensional 𝕜 E] in
/-- Rayleigh quotient expansion in an orthonormal eigenbasis. -/
private theorem re_inner_eq_sum {ι : Type*} [Fintype ι] (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric)
    (e : OrthonormalBasis ι 𝕜 E) (ν : ι → ℝ) (he : ∀ j, T (e j) = (ν j : 𝕜) • e j) (x : E) :
    RCLike.re ⟪x, T x⟫_𝕜 = ∑ j, ν j * ‖⟪e j, x⟫_𝕜‖ ^ 2 := by
  have h1 : ⟪x, T x⟫_𝕜 = ∑ j, ⟪x, e j⟫_𝕜 * ⟪e j, T x⟫_𝕜 := (e.sum_inner_mul_inner x (T x)).symm
  have h2 : ∀ j, ⟪e j, T x⟫_𝕜 = (ν j : 𝕜) * ⟪e j, x⟫_𝕜 := by
    intro j
    rw [← hT, he, inner_smul_left, RCLike.conj_ofReal]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h2, ← inner_conj_symm x (e j), mul_left_comm, RCLike.conj_mul]
  rw [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
omit [FiniteDimensional 𝕜 E] in
private theorem re_inner_le_of_orth_head (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 E) (ν : Fin n → ℝ) (hν : Antitone ν)
    (he : ∀ j, T (e j) = (ν j : 𝕜) • e j) (i : Fin n) (x : E)
    (hx : ∀ j, j < i → ⟪e j, x⟫_𝕜 = 0) :
    RCLike.re ⟪x, T x⟫_𝕜 ≤ ν i * ‖x‖ ^ 2 := by
  rw [re_inner_eq_sum T hT e ν he x, ← e.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases lt_or_ge j i with h | h
  · simp [hx j h]
  · exact mul_le_mul_of_nonneg_right (hν h) (by positivity)
omit [FiniteDimensional 𝕜 E] in
private theorem le_re_inner_of_orth_tail (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 E) (ν : Fin n → ℝ) (hν : Antitone ν)
    (he : ∀ j, T (e j) = (ν j : 𝕜) • e j) (i : Fin n) (x : E)
    (hx : ∀ j, i < j → ⟪e j, x⟫_𝕜 = 0) :
    ν i * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜 := by
  rw [re_inner_eq_sum T hT e ν he x, ← e.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · simp [hx j h]
  · exact mul_le_mul_of_nonneg_right (hν h) (by positivity)
private theorem exists_ne_zero_orth {ι : Type*} [Fintype ι] (v : ι → E)
    (h : Fintype.card ι < Module.finrank 𝕜 E) :
    ∃ x : E, x ≠ 0 ∧ ∀ k, ⟪v k, x⟫_𝕜 = 0 := by
  let f : E →ₗ[𝕜] (ι → 𝕜) := LinearMap.pi fun k => innerₛₗ 𝕜 (v k)
  have hker : LinearMap.ker f ≠ ⊥ :=
    f.ker_ne_bot_of_finrank_lt (by rwa [Module.finrank_fintype_fun_eq_card])
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨x, hx0, fun k => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hx) k
  simpa [f] using this
private theorem eigenvalues_le_of_forall (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) {ι : Type*} [Fintype ι] (u : ι → E)
    (hu : Fintype.card ι ≤ i) (c : ℝ)
    (h : ∀ x, (∀ k, ⟪u k, x⟫_𝕜 = 0) → RCLike.re ⟪x, T x⟫_𝕜 ≤ c * ‖x‖ ^ 2) :
    hT.eigenvalues hn i ≤ c := by
  let b := hT.eigenvectorBasis hn
  let w : ι ⊕ Fin (n - 1 - i) → E :=
    Sum.elim u fun j => b ⟨i + 1 + j, by omega⟩
  have hcard : Fintype.card (ι ⊕ Fin (n - 1 - i)) < Module.finrank 𝕜 E := by
    rw [Fintype.card_sum, Fintype.card_fin, hn]
    have := i.2
    omega
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_orth w hcard
  have h1 := h x (fun k => hx (Sum.inl k))
  have h2 := le_re_inner_of_orth_tail T hT b _ (hT.eigenvalues_antitone hn)
    (hT.apply_eigenvectorBasis hn) i x (fun j hj => by
      have := hx (Sum.inr ⟨j - i - 1, by omega⟩)
      simp only [w, Sum.elim_inr] at this
      convert this using 3
      ext
      simp only
      omega)
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right (h2.trans h1) hpos
end
end InfrastructureA
section InfrastructureB
open scoped InnerProductSpace
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
private theorem re_inner_adjoint_comp_self (S : E →ₗ[𝕜] E) (x : E) :
    RCLike.re ⟪x, (S.adjoint ∘ₗ S) x⟫_𝕜 = ‖S x‖ ^ 2 := by
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
private theorem sv_sq (T : E →ₗ[𝕜] E) {i : ℕ} (hi : i < Module.finrank 𝕜 E) :
    T.singularValues i ^ 2 = T.isSymmetric_adjoint_comp_self.eigenvalues rfl ⟨i, hi⟩ := by
  exact T.sq_singularValues_of_lt rfl hi
private theorem sv_le_of_forall (T : E →ₗ[𝕜] E) (i : ℕ) {ι : Type*} [Fintype ι] (u : ι → E)
    (hu : Fintype.card ι ≤ i) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x, (∀ k, ⟪u k, x⟫_𝕜 = 0) → ‖T x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2) :
    T.singularValues i ≤ c := by
  by_cases hi : i < Module.finrank 𝕜 E
  · rw [T.singularValues_of_lt rfl hi]
    have := eigenvalues_le_of_forall _ T.isSymmetric_adjoint_comp_self rfl ⟨i, hi⟩ u hu (c ^ 2)
      (fun x hx => by rw [re_inner_adjoint_comp_self]; exact h x hx)
    calc √(T.isSymmetric_adjoint_comp_self.eigenvalues rfl ⟨i, hi⟩) ≤ √(c ^ 2) :=
          Real.sqrt_le_sqrt this
      _ = c := Real.sqrt_sq hc
  · rw [T.singularValues_of_finrank_le (by omega)]
    exact hc
private theorem norm_apply_sq_le_of_orth (T : E →ₗ[𝕜] E) {i : ℕ} (hi : i < Module.finrank 𝕜 E)
    (x : E)
    (hx : ∀ j : Fin (Module.finrank 𝕜 E), (j : ℕ) < i →
      ⟪T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl j, x⟫_𝕜 = 0) :
    ‖T x‖ ^ 2 ≤ T.singularValues i ^ 2 * ‖x‖ ^ 2 := by
  rw [← re_inner_adjoint_comp_self, sv_sq T hi]
  exact re_inner_le_of_orth_head _ T.isSymmetric_adjoint_comp_self _ _
    (T.isSymmetric_adjoint_comp_self.eigenvalues_antitone rfl)
    (T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl) ⟨i, hi⟩ x hx
private theorem sv_comp_right_le (T S : E →ₗ[𝕜] E) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ v, ‖S v‖ ≤ C * ‖v‖) (i : ℕ) :
    (T ∘ₗ S).singularValues i ≤ T.singularValues i * C := by
  by_cases hi : i < Module.finrank 𝕜 E
  · refine sv_le_of_forall (T ∘ₗ S) i
      (fun j : Fin i => S.adjoint
        (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl ⟨j, hi.trans' j.2⟩))
      (by simp) _ (mul_nonneg (T.singularValues_nonneg i) hC0) fun x hx => ?_
    have h1 := norm_apply_sq_le_of_orth T hi (S x) (fun j hj => by
      rw [← LinearMap.adjoint_inner_left]
      exact hx ⟨j, hj⟩)
    have h2 : ‖S x‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC _) 2
    calc ‖(T ∘ₗ S) x‖ ^ 2 = ‖T (S x)‖ ^ 2 := rfl
      _ ≤ T.singularValues i ^ 2 * ‖S x‖ ^ 2 := h1
      _ ≤ T.singularValues i ^ 2 * (C ^ 2 * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (T.singularValues i * C) ^ 2 * ‖x‖ ^ 2 := by ring
  · rw [(T ∘ₗ S).singularValues_of_finrank_le (by omega),
      T.singularValues_of_finrank_le (by omega), zero_mul]
end
end InfrastructureB
section InfrastructureC
open Finset
section
end
end InfrastructureC
section InfrastructureD
open scoped InnerProductSpace
open Finset
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
set_option quotPrecheck false in
local notation "bas" T => (LinearMap.isSymmetric_adjoint_comp_self T).eigenvectorBasis rfl
end
end InfrastructureD
section InfrastructureE
open scoped InnerProductSpace
open Finset
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
set_option quotPrecheck false in
local notation "bas" T => (LinearMap.isSymmetric_adjoint_comp_self T).eigenvectorBasis rfl
private theorem sum_rpow_mul_const (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (C : ℝ) (hC : 0 ≤ C)
    {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ s, (f i * C) ^ p) ^ (1 / p) = (∑ i ∈ s, f i ^ p) ^ (1 / p) * C := by
  simp_rw [Real.mul_rpow (hf _) hC]
  rw [← Finset.sum_mul, Real.mul_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _)
    (Real.rpow_nonneg hC _), ← Real.rpow_mul hC, mul_one_div_cancel hp.ne', Real.rpow_one]
end
end InfrastructureE
section InfrastructureF
open scoped InnerProductSpace
open Finset
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end
section MatrixEigenbasis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end MatrixEigenbasis
end InfrastructureF
end SYK.MatrixAnalysis
end
end
end

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open SYK SYK.MatrixAnalysis
open scoped InnerProductSpace
open Finset
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
set_option quotPrecheck false in
local notation "bas" T => (LinearMap.isSymmetric_adjoint_comp_self T).eigenvectorBasis rfl
namespace SYK.MatrixAnalysis
theorem _root_.solution (T S : E →ₗ[𝕜] E) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ v, ‖S v‖ ≤ C * ‖v‖) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ range (Module.finrank 𝕜 E), (T ∘ₗ S).singularValues i ^ p) ^ (1 / p) ≤
      (∑ i ∈ range (Module.finrank 𝕜 E), T.singularValues i ^ p) ^ (1 / p) * C := by
  rw [← sum_rpow_mul_const _ _ (fun i => T.singularValues_nonneg i) C hC0 hp]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg ((T ∘ₗ S).singularValues_nonneg i) _)
    (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  exact Real.rpow_le_rpow ((T ∘ₗ S).singularValues_nonneg i)
    (sv_comp_right_le T S C hC0 hC i) hp.le
end SYK.MatrixAnalysis
