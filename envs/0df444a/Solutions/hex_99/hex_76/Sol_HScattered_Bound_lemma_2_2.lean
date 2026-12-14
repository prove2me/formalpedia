-- Prove2me | solution 1 for HScattered.Bound.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:33:30.305305+00:00
-- url     : https://prove2.me/submissions/eaf93744-eca2-4454-92c0-09ccb804a596

import Mathlib
import Definitions.hex_31.hex_82.Def_HScattered_Bound_IsHScattered

open HScattered.Bound

namespace P2M_9976c22c

open Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Fintype F]

/-- Frobenius power `x ↦ x ^ (q ^ j)` as an `F`-linear map. -/
noncomputable def frobPow (j : ℕ) : K →ₗ[F] K :=
  ((FiniteField.frobeniusAlgHom F K) ^ j).toLinearMap

lemma frobPow_apply (j : ℕ) (x : K) : frobPow (F := F) j x = x ^ (Fintype.card F ^ j) := by
  simp only [frobPow, AlgHom.toLinearMap_apply, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom]
  rw [pow_iterate]

omit [Algebra F K] in
lemma root_bound {r : ℕ} (a : Fin r → K) (ha : a ≠ 0) (T : Set K)
    (hT : ∀ x ∈ T, ∑ j : Fin r, a j * x ^ (Fintype.card F ^ (j : ℕ)) = 0) :
    T.ncard ≤ Fintype.card F ^ (r - 1) := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  let p : K[X] := ∑ j : Fin r, C (a j) * X ^ (Fintype.card F ^ (j : ℕ))
  have hp0 : p ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j, a j ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    intro hp
    have h1 := congrArg (fun p : K[X] => p.coeff (Fintype.card F ^ (j₀ : ℕ))) hp
    simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at h1
    rw [Finset.sum_eq_single j₀] at h1
    · simp at h1
      exact hj₀ h1
    · intro j _ hj
      have hne : Fintype.card F ^ (j₀ : ℕ) ≠ Fintype.card F ^ (j : ℕ) := by
        intro h
        exact hj (Fin.ext (Nat.pow_right_injective hq h).symm)
      simp [hne]
    · simp
  have hdeg : p.natDegree ≤ Fintype.card F ^ (r - 1) := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := j.isLt
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hTsub : T ⊆ (p.roots.toFinset : Set K) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact hT x hx
  calc T.ncard ≤ (p.roots.toFinset : Set K).ncard :=
        Set.ncard_le_ncard hTsub (Finset.finite_toSet _)
    _ = p.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ ≤ Fintype.card F ^ (r - 1) := hdeg

end P2M_9976c22c

open P2M_9976c22c

theorem solution {F K V : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V]
    [Fintype F] [Fintype K] [FiniteDimensional K V]
    (hr : 2 ≤ Module.finrank K V) (i : ℕ)
    (hri : Module.finrank K V ≤ i) (hin : i ≤ Module.finrank F K) :
    ∃ W : Submodule F V, Module.finrank F W = i ∧
      IsHScattered F K (Module.finrank K V - 1) W := by
  classical
  obtain ⟨r, hr_def⟩ : ∃ r, Module.finrank K V = r := ⟨_, rfl⟩
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  -- basis of V over K
  let b : Module.Basis (Fin r) K V := Module.finBasisOfFinrankEq K V hr_def
  -- an F-subspace S of K of dimension i
  let c : Module.Basis (Fin (Module.finrank F K)) F K := Module.finBasis F K
  let S : Submodule F K := Submodule.span F (Set.range (⇑c ∘ Fin.castLE hin))
  have hS : Module.finrank F S = i :=
    (finrank_span_eq_card (c.linearIndependent.comp _ (Fin.castLE_injective hin))).trans
      (Fintype.card_fin i)
  -- the map φ
  let φ : K →ₗ[F] V := ∑ j : Fin r, (frobPow (F := F) (j : ℕ)).smulRight (b j)
  have hφ : ∀ x, φ x = ∑ j : Fin r, x ^ (Fintype.card F ^ (j : ℕ)) • b j := by
    intro x
    simp only [φ, LinearMap.sum_apply, LinearMap.smulRight_apply, frobPow_apply]
  have hφinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun x hx => ?_
    rw [hφ] at hx
    have := Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun j => x ^ (Fintype.card F ^ (j : ℕ))) hx ⟨0, by omega⟩
    simpa using this
  have hψφ : ∀ (ψ : V →ₗ[K] K) x,
      ψ (φ x) = ∑ j : Fin r, ψ (b j) * x ^ (Fintype.card F ^ (j : ℕ)) := by
    intro ψ x
    rw [hφ, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hψa : ∀ ψ : V →ₗ[K] K, ψ ≠ 0 → (fun j => ψ (b j)) ≠ 0 := by
    intro ψ hψ h
    apply hψ
    apply b.ext
    intro j
    simpa using congrFun h j
  have : Finite V := Module.finite_of_finite K
  let U : Submodule F V := S.map φ
  refine ⟨U, ?_, ?_⟩
  · exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φ hφinj S)).symm.trans hS
  unfold IsHScattered
  refine ⟨by omega, by omega, ?_, ?_⟩
  · by_contra hne
    obtain ⟨ψ, hψ0, hψ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    have hroots : ∀ x ∈ (S : Set K),
        ∑ j : Fin r, ψ (b j) * x ^ (Fintype.card F ^ (j : ℕ)) = 0 := by
      intro x hx
      rw [← hψφ]
      exact hψ (Submodule.subset_span (Submodule.mem_map_of_mem hx))
    have h1 := root_bound (F := F) _ (hψa ψ hψ0) _ hroots
    have h2 : (S : Set K).ncard = Fintype.card F ^ i := by
      rw [← Nat.card_coe_set_eq, show Nat.card ((S : Set K)) = Nat.card S from rfl,
        Module.natCard_eq_pow_finrank (K := F), hS, Nat.card_eq_fintype_card]
    rw [h2] at h1
    have : Fintype.card F ^ (r - 1) < Fintype.card F ^ i := Nat.pow_lt_pow_right hq (by omega)
    omega
  · intro S' hS'
    have hS'top : S' ≠ ⊤ := by
      intro h
      rw [h, finrank_top] at hS'
      omega
    obtain ⟨ψ, hψ0, hψ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hS'top)
    have hT : ((S'.restrictScalars F ⊓ U : Submodule F V) : Set V) =
        φ '' (φ ⁻¹' ((S'.restrictScalars F ⊓ U : Submodule F V) : Set V)) := by
      rw [Set.image_preimage_eq_inter_range]
      symm
      apply Set.inter_eq_left.mpr
      intro v hv
      obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp (Submodule.mem_inf.mp hv).2
      exact ⟨x, rfl⟩
    have hroots : ∀ x ∈ φ ⁻¹' ((S'.restrictScalars F ⊓ U : Submodule F V) : Set V),
        ∑ j : Fin r, ψ (b j) * x ^ (Fintype.card F ^ (j : ℕ)) = 0 := by
      intro x hx
      rw [← hψφ]
      exact hψ (Submodule.mem_inf.mp hx).1
    have h1 := root_bound (F := F) _ (hψa ψ hψ0) _ hroots
    have h2 : ((S'.restrictScalars F ⊓ U : Submodule F V) : Set V).ncard ≤
        Fintype.card F ^ (r - 1) := by
      rw [hT]
      exact (Set.ncard_image_le (Set.toFinite _)).trans h1
    have h3 : ((S'.restrictScalars F ⊓ U : Submodule F V) : Set V).ncard =
        Fintype.card F ^ Module.finrank F ↥(S'.restrictScalars F ⊓ U) := by
      rw [← Nat.card_coe_set_eq,
        show Nat.card (((S'.restrictScalars F ⊓ U : Submodule F V) : Set V)) =
          Nat.card ↥(S'.restrictScalars F ⊓ U) from rfl,
        Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    rw [h3] at h2
    have := (Nat.pow_le_pow_iff_right hq).mp h2
    omega
