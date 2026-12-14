-- Prove2me | solution 1 for PathRecording.Supplement.theorem_5_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:07:28.697137+00:00
-- url     : https://prove2.me/submissions/64aa28df-898d-4d4e-bb2b-8c3905d993fe

import Mathlib
import Definitions.hex_7e.hex_9a.Def_PathRecording_Supplement_IsIrrepAlg

set_option autoImplicit false

open PathRecording.Supplement

namespace P2M_b65931f1

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- the regular trace `a ↦ tr(L_a)` as a linear functional -/
noncomputable def trL : A →ₗ[ℂ] ℂ := (LinearMap.trace ℂ A).comp (LinearMap.mul ℂ A)

lemma trL_apply (u : A) : trL u = LinearMap.trace ℂ A (LinearMap.mulLeft ℂ u) := by
  unfold trL
  rw [LinearMap.comp_apply]
  congr 1

lemma trL_mul_comm (u v : A) : trL (u * v) = trL (v * u) := by
  rw [trL_apply, trL_apply, LinearMap.mulLeft_mul, LinearMap.mulLeft_mul]
  exact LinearMap.trace_mul_comm ℂ _ _

section dual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma repr_eq (σ : Module.Basis ι ℂ A) (σd : ι → A)
    (hσd : ∀ i j, trL (σd i * σ j) = if i = j then 1 else 0) (w : A) (j : ι) :
    σ.repr w j = trL (σd j * w) := by
  conv_rhs => rw [← σ.sum_repr w]
  rw [Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, hσd, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma expand (σ : Module.Basis ι ℂ A) (σd : ι → A)
    (hσd : ∀ i j, trL (σd i * σ j) = if i = j then 1 else 0) (w : A) :
    w = ∑ j, trL (σd j * w) • σ j := by
  conv_lhs => rw [← σ.sum_repr w]
  simp only [repr_eq σ σd hσd]

omit [DecidableEq ι] in
lemma trL_mul_eq_zero (σ : Module.Basis ι ℂ A) (u : A) (hu : ∀ k, trL (u * σ k) = 0) (w : A) :
    trL (u * w) = 0 := by
  rw [← σ.sum_repr w, Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, hu, smul_zero, Finset.sum_const_zero]

lemma nondeg (σ : Module.Basis ι ℂ A) (σd : ι → A)
    (hσd : ∀ i j, trL (σd i * σ j) = if i = j then 1 else 0) (u : A)
    (hu : ∀ k, trL (u * σ k) = 0) : u = 0 := by
  rw [expand σ σd hσd u]
  apply Finset.sum_eq_zero
  intro j _
  rw [trL_mul_comm, trL_mul_eq_zero σ u hu, zero_smul]

lemma expand_dual (σ : Module.Basis ι ℂ A) (σd : ι → A)
    (hσd : ∀ i j, trL (σd i * σ j) = if i = j then 1 else 0) (w : A) :
    w = ∑ j, trL (w * σ j) • σd j := by
  have h := nondeg σ σd hσd (w - ∑ j, trL (w * σ j) • σd j) (by
    intro k
    rw [sub_mul, map_sub, Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, hσd, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self])
  exact sub_eq_zero.mp h

lemma trL_eq_sum (σ : Module.Basis ι ℂ A) (σd : ι → A)
    (hσd : ∀ i j, trL (σd i * σ j) = if i = j then 1 else 0) (z : A) :
    trL z = ∑ i, trL (σd i * (z * σ i)) := by
  rw [trL_apply, LinearMap.trace_eq_matrix_trace ℂ σ, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, repr_eq σ σd hσd]

lemma sum_mul_dual (σ : Module.Basis ι ℂ A) (σd : ι → A)
    (hσd : ∀ i j, trL (σd i * σ j) = if i = j then 1 else 0) :
    ∑ i, σ i * σd i = 1 := by
  have h := nondeg σ σd hσd (∑ i, σ i * σd i - 1) (by
    intro k
    rw [trL_mul_comm, mul_sub, mul_one, map_sub, sub_eq_zero, trL_eq_sum σ σd hσd (σ k),
      Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [trL_mul_comm (σd i), mul_assoc])
  exact sub_eq_zero.mp h

lemma linInd_dual (σ : Module.Basis ι ℂ A) (σd : ι → A)
    (hσd : ∀ i j, trL (σd i * σ j) = if i = j then 1 else 0) : LinearIndependent ℂ σd := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun w => trL (w * σ i)) hg
  simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, hσd, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_mul, map_zero] at h
  exact h

lemma sum_dual_mul [FiniteDimensional ℂ A] (σ : Module.Basis ι ℂ A) (σd : ι → A)
    (hσd : ∀ i j, trL (σd i * σ j) = if i = j then 1 else 0) :
    ∑ i, σd i * σ i = 1 := by
  let τ : Module.Basis ι ℂ A := basisOfLinearIndependentOfCardEqFinrank' σd
    (linInd_dual σ σd hσd) (Module.finrank_eq_card_basis σ).symm
  have hτ : ∀ i, τ i = σd i := fun i => by
    simp only [τ, coe_basisOfLinearIndependentOfCardEqFinrank']
  have h := sum_mul_dual τ σ (by
    intro i j
    rw [hτ, trL_mul_comm, hσd]
    exact if_congr eq_comm rfl rfl)
  simpa only [hτ] using h

lemma casimir (σ : Module.Basis ι ℂ A) (σd : ι → A)
    (hσd : ∀ i j, trL (σd i * σ j) = if i = j then 1 else 0)
    {m n : ℕ} (ρ : A →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ) (ρ' : A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (E : Matrix (Fin m) (Fin n) ℂ) (x : A) :
    ρ x * (∑ i, ρ (σ i) * E * ρ' (σd i)) = (∑ i, ρ (σ i) * E * ρ' (σd i)) * ρ' x := by
  have h1 : ∀ i, x * σ i = ∑ j, trL (σd j * (x * σ i)) • σ j := fun i => expand σ σd hσd _
  have h2 : ∀ i, σd i * x = ∑ j, trL ((σd i * x) * σ j) • σd j :=
    fun i => expand_dual σ σd hσd _
  calc ρ x * (∑ i, ρ (σ i) * E * ρ' (σd i))
      = ∑ i, ρ (x * σ i) * E * ρ' (σd i) := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_mul]
        simp only [Matrix.mul_assoc]
    _ = ∑ i, ∑ j, trL (σd j * (x * σ i)) • (ρ (σ j) * E * ρ' (σd i)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        conv_lhs => rw [h1 i]
        rw [map_sum, Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_smul, Matrix.smul_mul, Matrix.smul_mul]
    _ = ∑ i, ∑ j, trL ((σd i * x) * σ j) • (ρ (σ i) * E * ρ' (σd j)) := by
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ i, ρ (σ i) * E * ρ' (σd i * x) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        conv_rhs => rw [h2 i]
        rw [map_sum, Matrix.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_smul, Matrix.mul_smul]
    _ = (∑ i, ρ (σ i) * E * ρ' (σd i)) * ρ' x := by
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_mul]
        simp only [Matrix.mul_assoc]

end dual

section schur

lemma eq_zero_of_mulVecLin {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ) (h : T.mulVecLin = 0) :
    T = 0 := by
  apply Matrix.toLin'.injective
  rw [map_zero, Matrix.toLin'_apply']
  exact h

lemma schur_dichotomy {m n : ℕ} (ρ : A →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (ρ' : A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hρ : IsIrrepAlg ρ) (hρ' : IsIrrepAlg ρ') (T : Matrix (Fin m) (Fin n) ℂ)
    (hT : ∀ x, ρ x * T = T * ρ' x) : T = 0 ∨ AlgRepEquiv ρ ρ' := by
  by_cases h0 : T = 0
  · exact Or.inl h0
  right
  have hker := hρ'.2 (LinearMap.ker T.mulVecLin) (by
    intro a v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hT, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero])
  have hran := hρ.2 (LinearMap.range T.mulVecLin) (by
    intro a v hv
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv
    rw [LinearMap.mem_range]
    refine ⟨(ρ' a).mulVec u, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, ← hT, ← Matrix.mulVec_mulVec])
  have hker' : LinearMap.ker T.mulVecLin = ⊥ := by
    rcases hker with h | h
    · exact h
    · exact absurd (eq_zero_of_mulVecLin T (LinearMap.ker_eq_top.mp h)) h0
  have hran' : LinearMap.range T.mulVecLin = ⊤ := by
    rcases hran with h | h
    · exact absurd (eq_zero_of_mulVecLin T (LinearMap.range_eq_bot.mp h)) h0
    · exact h
  let e := LinearEquiv.ofBijective T.mulVecLin
    ⟨LinearMap.ker_eq_bot.mp hker', LinearMap.range_eq_top.mp hran'⟩
  refine ⟨T, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_, hT⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, Matrix.toLin'_apply', LinearMap.id_apply]
    exact e.apply_symm_apply v
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, Matrix.toLin'_apply', LinearMap.id_apply]
    exact e.symm_apply_apply v

lemma schur_scalar {n : ℕ} (ρ : A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hρ : IsIrrepAlg ρ)
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : ∀ x, ρ x * T = T * ρ x) : ∃ μ : ℂ, T = μ • 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hρ.1⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T.mulVecLin)
  refine ⟨μ, ?_⟩
  have hW := hρ.2 (Module.End.eigenspace (T.mulVecLin) μ) (by
    intro a v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hT, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul])
  rcases hW with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.mp hμ)
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv : v ∈ Module.End.eigenspace (T.mulVecLin) μ := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hv, Matrix.smul_mulVec,
      Matrix.one_mulVec]

end schur

lemma entry_single {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin m) (c : Fin n) (a : Fin m) (d : Fin n) :
    (P * Matrix.single b c (1 : ℂ) * Q) a d = P a b * Q c d := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

end P2M_b65931f1

open P2M_b65931f1

theorem solution {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] [IsSemisimpleRing A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Module.Basis ι ℂ A) (σd : ι → A)
    (hσd : ∀ i j, LinearMap.trace ℂ A (LinearMap.mulLeft ℂ (σd i * σ j)) = if i = j then 1 else 0) :
    (∀ (n : ℕ) (ρ : A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ), IsIrrepAlg ρ →
        ∀ a b c d : Fin n,
          ∑ i, ρ (σ i) a b * ρ (σd i) c d = if a = d ∧ b = c then ((n : ℂ))⁻¹ else 0) ∧
    (∀ (m n : ℕ) (ρ : A →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ) (ρ' : A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ),
        IsIrrepAlg ρ → IsIrrepAlg ρ' → ¬ AlgRepEquiv ρ ρ' →
        ∀ (a b : Fin m) (c d : Fin n), ∑ i, ρ (σ i) a b * ρ' (σd i) c d = 0) := by
  have hσd' : ∀ i j, trL (σd i * σ j) = if i = j then 1 else 0 := by
    intro i j
    rw [trL_apply]
    exact hσd i j
  constructor
  · intro n ρ hρ a b c d
    obtain ⟨μ, hμ⟩ := schur_scalar ρ hρ (∑ i, ρ (σ i) * Matrix.single b c (1 : ℂ) * ρ (σd i))
      (casimir σ σd hσd' ρ ρ _)
    have hentry : ∀ a' d', ∑ i, ρ (σ i) a' b * ρ (σd i) c d' = μ * (if a' = d' then 1 else 0) := by
      intro a' d'
      have h := congrFun (congrFun hμ a') d'
      rw [Matrix.sum_apply] at h
      simp only [entry_single] at h
      rw [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsum : (n : ℂ) * μ = if b = c then 1 else 0 := by
      have h1 : ∑ a', ∑ i, ρ (σ i) a' b * ρ (σd i) c a' = (n : ℂ) * μ := by
        simp [hentry]
      have h2 : ∑ a', ∑ i, ρ (σ i) a' b * ρ (σd i) c a' = (ρ (∑ i, σd i * σ i)) c b := by
        rw [map_sum, Matrix.sum_apply, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_mul, Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun a' _ => ?_)
        ring
      rw [sum_dual_mul σ σd hσd', map_one, Matrix.one_apply] at h2
      rw [← h1, h2]
      exact if_congr eq_comm rfl rfl
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
    rw [hentry]
    have hμ' : μ = (if b = c then 1 else 0) / n := by
      rw [← hsum]
      exact (mul_div_cancel_left₀ μ hn).symm
    rw [hμ']
    by_cases had : a = d <;> by_cases hbc : b = c <;> simp [had, hbc]
  · intro m n ρ ρ' hρ hρ' hne a b c d
    rcases schur_dichotomy ρ ρ' hρ hρ' (∑ i, ρ (σ i) * Matrix.single b c (1 : ℂ) * ρ' (σd i))
      (casimir σ σd hσd' ρ ρ' _) with h | h
    · have h' := congrFun (congrFun h a) d
      rw [Matrix.sum_apply] at h'
      simpa only [entry_single, Matrix.zero_apply] using h'
    · exact absurd h hne
