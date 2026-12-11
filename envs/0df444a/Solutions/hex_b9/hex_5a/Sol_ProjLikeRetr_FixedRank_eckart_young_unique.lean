-- Prove2me | solution 1 for ProjLikeRetr.FixedRank.eckart_young_unique
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T14:24:18.162848+00:00
-- url     : https://prove2.me/submissions/397a7740-021b-4d72-9fe2-bbe266bf72b0

import Mathlib
import Definitions.hex_76.hex_ba.Def_RandomGradFree_Nonsmooth_IsMetricProjection
import Definitions.hex_62.hex_50.Def_ProjLikeRetr_FixedRank_rankSet
import Definitions.hex_44.hex_a6.Def_ProjLikeRetr_FixedRank_SVD

/-!
Self-contained submission bundle for ProjLikeRetr.FixedRank (wave6 shortlist, idx 2845).

Contains, in order:
1. Atlas `MathlibExt.Analysis.InnerProductSpace.EckartYoungWanted` (operator-norm
   Eckart–Young, proved; 4 stale `ite_eq_left/right/dite_eq_left` names patched to
   `if_pos/if_neg/dif_pos` for Mathlib 0df444a) — upstream:
   /work/resources/lean/facebookresearch/atlas-lean/MathlibExt/Analysis/InnerProductSpace/EckartYoung.lean
2. Atlas `SingularValuePerturbation` (Weyl: `abs_singularValues_sub_le`), same source tree.
3. This lane's bridge + targets (`opNorm_toEuclideanLin_le_frobenius`,
   `sv_lipschitz_proved`, `gap_3_8_proved`) in namespace `ProjLikeRetr.FixedRank`.

Exported top-level `theorem solution` (no namespace) proves each target; see end of file.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.EckartYoungWanted

/-- Master identity: expanding `T` on the eigenbasis of `T* ∘ T`, the squared norm
of a linear combination of the images is the eigenvalue-weighted sum. -/
private theorem norm_sq_sum_smul_image
    (𝕜 : Type*) [RCLike 𝕜]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E]
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) (n : ℕ) (hn : Module.finrank 𝕜 E = n)
    (d : Fin n → 𝕜) :
    ‖∑ i, d i • T ((T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn) i)‖ ^ 2 =
      ∑ i, (T.isSymmetric_adjoint_comp_self.eigenvalues hn) i * ‖d i‖ ^ 2 := by
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn with hb
  set ev := T.isSymmetric_adjoint_comp_self.eigenvalues hn with hev
  have hA : ∀ j, (LinearMap.adjoint T ∘ₗ T) (b j) = (ev j : 𝕜) • b j :=
    fun j => LinearMap.IsSymmetric.apply_eigenvectorBasis _ hn j
  have hpair : ∀ i j : Fin n,
      inner 𝕜 (T (b i)) (T (b j)) = (ev j : 𝕜) * (if i = j then (1 : 𝕜) else 0) := by
    intro i j
    have h : inner 𝕜 (T (b i)) (T (b j)) = inner 𝕜 (b i) ((LinearMap.adjoint T ∘ₗ T) (b j)) :=
      (LinearMap.adjoint_inner_right T (b i) (T (b j))).symm
    rw [h, hA j, inner_smul_right, b.inner_eq_ite]
  have estep : ∀ i j : Fin n,
      (starRingEnd 𝕜) (d i) * (d j * ((ev j : 𝕜) * (if i = j then (1 : 𝕜) else 0)))
        = (if i = j then (starRingEnd 𝕜) (d i) * (d i * (ev i : 𝕜)) else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij]
  have hcollapse : ∀ i : Fin n,
      (∑ j, (starRingEnd 𝕜) (d i) * (d j * ((ev j : 𝕜) *
        (if i = j then (1 : 𝕜) else 0)))) = ((ev i * ‖d i‖ ^ 2 : ℝ) : 𝕜) := by
    intro i
    simp_rw [estep i]
    rw [Finset.sum_ite_eq _ _ _]
    simp only [Finset.mem_univ, ite_true]
    have hc : (starRingEnd 𝕜) (d i) * d i = ((‖d i‖ ^ 2 : ℝ) : 𝕜) := by
      have hcm := RCLike.conj_mul (d i)
      exact_mod_cast hcm
    calc (starRingEnd 𝕜) (d i) * (d i * (ev i : 𝕜))
        = (ev i : 𝕜) * ((starRingEnd 𝕜) (d i) * d i) := by ring
      _ = (ev i : 𝕜) * ((‖d i‖ ^ 2 : ℝ) : 𝕜) := by rw [hc]
      _ = ((ev i * ‖d i‖ ^ 2 : ℝ) : 𝕜) := by rw [RCLike.ofReal_mul]
  have step1 : ∀ y : F, inner 𝕜 (∑ i, d i • T (b i)) (y)
      = ∑ i, (starRingEnd 𝕜) (d i) * inner 𝕜 (T (b i)) (y) := by
    intro y
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left]
  have hexpand : inner 𝕜 (∑ i, d i • T (b i)) (∑ j, d j • T (b j))
      = ((∑ i, (ev i * ‖d i‖ ^ 2 : ℝ) : ℝ) : 𝕜) := by
    rw [step1]
    simp only [inner_sum, inner_smul_right, Finset.mul_sum, hpair]
    simp only [hcollapse]
    rw [← map_sum]
  have hself : ((‖∑ i, d i • T (b i)‖ ^ 2 : ℝ) : 𝕜)
      = inner 𝕜 (∑ i, d i • T (b i)) (∑ i, d i • T (b i)) := by
    rw [inner_self_eq_norm_sq_to_K]
    exact_mod_cast rfl
  exact RCLike.ofReal_injective (hself.trans hexpand)

/-- Upper bound: the rank-`k` truncation `S` of `T` satisfies `‖T - S‖ ≤ σ_k`. -/
private theorem upper_bound
    (𝕜 : Type*) [RCLike 𝕜]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E]
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) (k : ℕ) :
    ∃ S : E →ₗ[𝕜] F, Module.finrank 𝕜 S.range ≤ k ∧
      ‖(T - S).toContinuousLinearMap‖ ≤ T.singularValues k := by
  set n := Module.finrank 𝕜 E with hn_def
  have hn : Module.finrank 𝕜 E = n := rfl
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn with hb
  set ev := T.isSymmetric_adjoint_comp_self.eigenvalues hn with hev
  have hev_eq : ∀ i : Fin n, ev i = T.singularValues i.val ^ 2 :=
    fun i => (LinearMap.sq_singularValues_of_lt T hn i.isLt).symm
  have hanti := T.singularValues_antitone
  set S : E →ₗ[𝕜] F := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
    (((innerSL 𝕜) (b i)).toLinearMap).smulRight (T (b i)) with hSdef
  have hSx : ∀ x : E, S x = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
      inner 𝕜 (b i) (x) • T (b i) := by
    intro x
    rw [hSdef, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.smulRight_apply]
    congr 1
  have hTx : ∀ x : E, T x = ∑ i, inner 𝕜 (b i) (x) • T (b i) := by
    intro x
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
  have hTS : ∀ x : E, (T - S) x =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k),
        inner 𝕜 (b i) (x) • T (b i) := by
    intro x
    rw [LinearMap.sub_apply, hTx x, hSx x]
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => i.val < k) (fun i => inner 𝕜 (b i) (x) • T (b i))
    rw [← hpart, add_sub_cancel_left]
  have hBeq : ∀ x : E, (T - S) x
      = ∑ i, (if i.val < k then (0 : 𝕜) else inner 𝕜 (b i) (x)) • T (b i) := by
    intro x
    rw [hTS x]
    have e1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k),
          inner 𝕜 (b i) (x) • T (b i))
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k),
          (if i.val < k then (0 : 𝕜) else inner 𝕜 (b i) (x)) • T (b i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [if_neg hi]
    have e2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k),
          (if i.val < k then (0 : 𝕜) else inner 𝕜 (b i) (x)) • T (b i))
        = ∑ i, (if i.val < k then (0 : 𝕜) else inner 𝕜 (b i) (x)) • T (b i) :=
      Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        rw [if_pos hi, zero_smul])
    rw [e1, e2]
  have hBnorm : ∀ x : E, ‖(T - S) x‖ ^ 2
      = ∑ i, ev i * ‖(if i.val < k then (0 : 𝕜) else inner 𝕜 (b i) (x))‖ ^ 2 := by
    intro x
    rw [hBeq x]
    exact norm_sq_sum_smul_image 𝕜 E F T n hn _
  have hterm : ∀ x : E, ∀ i : Fin n,
      ev i * ‖(if i.val < k then (0 : 𝕜) else inner 𝕜 (b i) (x))‖ ^ 2
        ≤ T.singularValues k ^ 2 * ‖inner 𝕜 (b i) (x)‖ ^ 2 := by
    intro x i
    by_cases hi : i.val < k
    · rw [if_pos hi, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
    · rw [if_neg hi]
      have hki : k ≤ i.val := not_lt.mp hi
      have hσ : T.singularValues i.val ≤ T.singularValues k := hanti hki
      have hnn : (0 : ℝ) ≤ T.singularValues i.val := T.singularValues_nonneg _
      rw [hev_eq i]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_left₀ hnn hσ 2
  have hsum : ∀ x : E,
      (∑ i, ev i * ‖(if i.val < k then (0 : 𝕜) else inner 𝕜 (b i) (x))‖ ^ 2)
        ≤ T.singularValues k ^ 2 * ‖x‖ ^ 2 := by
    intro x
    calc ∑ i, ev i * ‖(if i.val < k then (0 : 𝕜) else inner 𝕜 (b i) (x))‖ ^ 2
        ≤ ∑ i, T.singularValues k ^ 2 * ‖inner 𝕜 (b i) (x)‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ => hterm x i)
      _ = T.singularValues k ^ 2 * ∑ i, ‖inner 𝕜 (b i) (x)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = T.singularValues k ^ 2 * ‖x‖ ^ 2 := by
          rw [b.sum_sq_norm_inner_right x]
  have hpoint : ∀ x : E, ‖(T - S) x‖ ≤ T.singularValues k * ‖x‖ := by
    intro x
    have h2 : ‖(T - S) x‖ ^ 2 ≤ (T.singularValues k * ‖x‖) ^ 2 := by
      rw [hBnorm x, mul_pow]
      exact hsum x
    exact le_of_sq_le_sq h2
      (mul_nonneg (T.singularValues_nonneg k) (norm_nonneg x))
  have hop : ‖(T - S).toContinuousLinearMap‖ ≤ T.singularValues k := by
    apply ContinuousLinearMap.opNorm_le_bound _ (T.singularValues_nonneg k)
    exact hpoint
  have hrank : Module.finrank 𝕜 S.range ≤ k := by
    set w : Fin k → F := fun j =>
      if h : j.val < n then T (b ⟨j.val, h⟩) else 0 with hw
    have hle : S.range ≤ Submodule.span 𝕜 (Set.range w) := by
      intro y hy
      rw [LinearMap.mem_range] at hy
      obtain ⟨x, rfl⟩ := hy
      rw [hSx x]
      apply Submodule.sum_mem
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      apply Submodule.smul_mem _ _ _
      have h2 : w ⟨i.val, hi⟩ = T (b i) := by
        rw [hw]
        change (if h : i.val < n then T (b ⟨i.val, h⟩) else (0 : F)) = _
        rw [dif_pos i.isLt]
      exact Submodule.subset_span ⟨⟨i.val, hi⟩, h2⟩
    calc Module.finrank 𝕜 S.range
        ≤ Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range w)) :=
          Submodule.finrank_mono hle
      _ = (Set.range w).finrank 𝕜 := rfl
      _ ≤ k := le_trans (finrank_range_le_card w) (by simp)
  exact ⟨S, hrank, hop⟩

/-- Lower bound: every rank-`k` map `S` satisfies `σ_k ≤ ‖T - S‖`. -/
private theorem lower_bound
    (𝕜 : Type*) [RCLike 𝕜]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E]
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) (k : ℕ)
    (S : E →ₗ[𝕜] F) (hS : Module.finrank 𝕜 S.range ≤ k) :
    T.singularValues k ≤ ‖(T - S).toContinuousLinearMap‖ := by
  by_cases hkn : k < Module.finrank 𝕜 E
  · set n := Module.finrank 𝕜 E with hn_def
    have hn : Module.finrank 𝕜 E = n := rfl
    have hkn' : k + 1 ≤ n := hkn
    set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn with hb
    set ev := T.isSymmetric_adjoint_comp_self.eigenvalues hn with hev
    have hev_eq : ∀ i : Fin n, ev i = T.singularValues i.val ^ 2 :=
      fun i => (LinearMap.sq_singularValues_of_lt T hn i.isLt).symm
    have hanti := T.singularValues_antitone
    have hTx : ∀ x : E, T x = ∑ i, inner 𝕜 (b i) (x) • T (b i) := by
      intro x
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
    set m : Fin (n - (k + 1)) → Fin n :=
      fun j => ⟨k + 1 + j.val, by have h := j.isLt; omega⟩ with hm
    set Q : E →ₗ[𝕜] (Fin (n - (k + 1)) → 𝕜) :=
      LinearMap.pi (fun j => ((innerSL 𝕜) (b (m j))).toLinearMap) with hQdef
    have hQapply : ∀ (x : E) (j : Fin (n - (k + 1))),
        Q x j = inner 𝕜 (b (m j)) (x) := by
      intro x j
      rw [hQdef, LinearMap.pi_apply]
      exact innerSL_apply_apply 𝕜 _ _
    have hQrank : Module.finrank 𝕜 Q.range ≤ n - (k + 1) := by
      have h1 : Module.finrank 𝕜 Q.range
          ≤ Module.finrank 𝕜 (Fin (n - (k + 1)) → 𝕜) := by
        have hmo := Submodule.finrank_mono (s := Q.range) (t := ⊤) le_top
        rwa [finrank_top] at hmo
      rw [Module.finrank_pi] at h1
      simpa [Fintype.card_fin] using h1
    have hQker : k + 1 ≤ Module.finrank 𝕜 Q.ker := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Q
      rw [hn] at hrn
      omega
    have hSker : Module.finrank 𝕜 E - k ≤ Module.finrank 𝕜 S.ker := by
      have hrn := LinearMap.finrank_range_add_finrank_ker S
      omega
    have hU : 1 ≤ Module.finrank 𝕜 ↥(S.ker ⊓ Q.ker) := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq S.ker Q.ker
      have hle : Module.finrank 𝕜 ↥(S.ker ⊔ Q.ker) ≤ n := by
        have hmo := Submodule.finrank_mono (s := S.ker ⊔ Q.ker) (t := ⊤) le_top
        rwa [finrank_top, hn] at hmo
      omega
    have hUne : S.ker ⊓ Q.ker ≠ ⊥ := by
      intro hcon
      rw [hcon, finrank_bot] at hU
      omega
    obtain ⟨x, hxmem, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
    rw [Submodule.mem_inf] at hxmem
    obtain ⟨hxS, hxQ⟩ := hxmem
    have hSx0 : S x = 0 := LinearMap.mem_ker.mp hxS
    have hQx0 : Q x = 0 := LinearMap.mem_ker.mp hxQ
    have hvan : ∀ i : Fin n, k + 1 ≤ i.val → inner 𝕜 (b i) (x) = 0 := by
      intro i hi
      have h0 : Q x ⟨i.val - (k + 1), by omega⟩ = 0 := by rw [hQx0]; rfl
      rw [hQapply] at h0
      have hvv : k + 1 + (i.val - (k + 1)) = i.val := by omega
      have hmi : m ⟨i.val - (k + 1), by omega⟩ = i := Fin.ext hvv
      rw [hmi] at h0
      exact h0
    have hTSx : (T - S) x = T x := by rw [LinearMap.sub_apply, hSx0, sub_zero]
    have hTnorm : ‖T x‖ ^ 2 = ∑ i, ev i * ‖inner 𝕜 (b i) (x)‖ ^ 2 := by
      conv_lhs => rw [hTx x]
      exact norm_sq_sum_smul_image 𝕜 E F T n hn _
    have hvan_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val ≤ k),
          T.singularValues k ^ 2 * ‖inner 𝕜 (b i) (x)‖ ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h0 : inner 𝕜 (b i) (x) = 0 := hvan i (by omega)
      simp [h0]
    have hPx : T.singularValues k ^ 2 * ‖x‖ ^ 2
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k),
          T.singularValues k ^ 2 * ‖inner 𝕜 (b i) (x)‖ ^ 2 := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n => i.val ≤ k)
        (fun i => T.singularValues k ^ 2 * ‖inner 𝕜 (b i) (x)‖ ^ 2)
      calc T.singularValues k ^ 2 * ‖x‖ ^ 2
          = ∑ i, T.singularValues k ^ 2 * ‖inner 𝕜 (b i) (x)‖ ^ 2 := by
            rw [← b.sum_sq_norm_inner_right x, Finset.mul_sum]
        _ = _ := by rw [← hpart, hvan_sum, add_zero]
    have hsplit : (∑ i, ev i * ‖inner 𝕜 (b i) (x)‖ ^ 2)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k),
          ev i * ‖inner 𝕜 (b i) (x)‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hni
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hni
      have h0 : inner 𝕜 (b i) (x) = 0 := hvan i (by omega)
      simp [h0]
    have hlow : T.singularValues k ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
      rw [hTnorm, hsplit, hPx]
      apply Finset.sum_le_sum
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hσ : T.singularValues k ≤ T.singularValues i.val := hanti hi
      have hnn : (0 : ℝ) ≤ T.singularValues k := T.singularValues_nonneg _
      rw [hev_eq i]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_left₀ hnn hσ 2
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hle : T.singularValues k * ‖x‖
        ≤ ‖(T - S).toContinuousLinearMap‖ * ‖x‖ := by
      have h1 : T.singularValues k * ‖x‖ ≤ ‖(T - S) x‖ := by
        have h2 : (T.singularValues k * ‖x‖) ^ 2 ≤ ‖(T - S) x‖ ^ 2 := by
          rw [mul_pow, hTSx]
          exact hlow
        exact le_of_sq_le_sq h2 (norm_nonneg _)
      have h3 : ‖(T - S) x‖ ≤ ‖(T - S).toContinuousLinearMap‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm (T - S).toContinuousLinearMap x
      exact le_trans h1 h3
    exact le_of_mul_le_mul_right hle hxpos
  · have hle : Module.finrank 𝕜 E ≤ k := not_lt.mp hkn
    have h0 : T.singularValues k = 0 := T.singularValues_of_finrank_le hle
    rw [h0]
    exact norm_nonneg _

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

/--
**Eckart–Young theorem in operator norm.** Let $E$ and $F$ be finite-dimensional inner product
spaces over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let $T : E \to F$ be a linear map and let
$k \ge 0$ be an integer. The infimum of the operator norms $\|T - S\|$ over all linear maps
$S : E \to F$ whose range has dimension at most $k$ equals $\sigma_k(T)$, where
$\sigma_0(T) \ge \sigma_1(T) \ge \cdots$ are the singular values of $T$ listed with multiplicity
and indexed from $0$, and $\sigma_j(T) = 0$ for $j \ge \dim E$.

Proves `Wanted` entry `eckartYoung_best_rank_approx_operator_norm`.

Source: C. Eckart and G. Young, The Approximation of One Matrix by Another of Lower Rank,
Psychometrika 1 (1936), 211-218, DOI 10.1007/BF02288367; unitary-invariant extension L. Mirsky, QJM
11 (1960), DOI 10.1093/qmath/11.1.50.
-/
theorem eckartYoung_best_rank_approx_operator_norm
    (T : E →ₗ[𝕜] F) (k : ℕ) :
    sInf
        { r : ℝ |
          ∃ S : E →ₗ[𝕜] F,
            Module.finrank 𝕜 S.range ≤ k ∧
              r = ‖(T - S).toContinuousLinearMap‖ } =
      T.singularValues k := by
  have hbdd : BddBelow { r : ℝ | ∃ S : E →ₗ[𝕜] F,
      Module.finrank 𝕜 S.range ≤ k ∧
        r = ‖(T - S).toContinuousLinearMap‖ } := by
    refine ⟨0, fun r hr => ?_⟩
    obtain ⟨S, -, rfl⟩ := hr
    exact norm_nonneg _
  apply le_antisymm
  · obtain ⟨S₀, hS₀r, hS₀n⟩ := upper_bound 𝕜 E F T k
    have hmem : ‖(T - S₀).toContinuousLinearMap‖ ∈ { r : ℝ |
        ∃ S : E →ₗ[𝕜] F,
          Module.finrank 𝕜 S.range ≤ k ∧
            r = ‖(T - S).toContinuousLinearMap‖ } :=
      ⟨S₀, hS₀r, rfl⟩
    exact le_trans (csInf_le hbdd hmem) hS₀n
  · apply le_csInf
    · refine ⟨_, ⟨0, ?_, rfl⟩⟩
      rw [LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le k
    · intro b hb
      obtain ⟨S, hSr, rfl⟩ := hb
      exact lower_bound 𝕜 E F T k S hSr

end MathlibExt.Analysis.InnerProductSpace.EckartYoungWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The spectral norm and the perturbation of singular values

Two consequences of the Eckart–Young theorem in operator norm
(`EckartYoungWanted.eckartYoung_best_rank_approx_operator_norm`) for a linear map
`T : E → F` between finite-dimensional inner product spaces:

* `opNorm_eq_singularValues_zero`: the operator `2`-norm is the largest singular value,
  `‖T‖₂ = σ_0(T)` (Trefethen and Bau, *Numerical Linear Algebra*, Theorem 5.3; the case `k = 0`
  of Eckart–Young, since the only map of rank `0` is `0`).
* `abs_singularValues_sub_le`: **singular values are perfectly conditioned** (Weyl's inequality
  for singular values): `|σ_k(T) - σ_k(U)| ≤ ‖T - U‖₂` for every `k`. A perturbation of norm `ε`
  moves every singular value by at most `ε`, whatever the matrix; this is why the SVD is a
  well-conditioned problem in the sense of Trefethen–Bau, Lecture 12, in contrast with the
  eigenvalues of non-normal matrices.

Singular values are zero-indexed and `σ_k = 0` for `k ≥ dim E` (Mathlib's
`LinearMap.singularValues`).

## References

* L. N. Trefethen, D. Bau III, *Numerical Linear Algebra*, SIAM, 1997, Theorem 5.3 and
  Lecture 12.
* G. H. Golub, C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins, 2013,
  Section 8.6.1.
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge, 2013, Section 7.3.
* H. Weyl, *Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller
  Differentialgleichungen*, Math. Ann. 71 (1912), 441–479.
-/

@[expose] public section

open MathlibExt.Analysis.InnerProductSpace.EckartYoungWanted

namespace MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

-- The set of operator-norm distances from `T` to maps of rank at most `k`.
private abbrev distSet (T : E →ₗ[𝕜] F) (k : ℕ) : Set ℝ :=
  {r : ℝ | ∃ S : E →ₗ[𝕜] F, Module.finrank 𝕜 S.range ≤ k ∧
    r = ‖(T - S).toContinuousLinearMap‖}

omit [FiniteDimensional 𝕜 F] in
private lemma distSet_nonempty (T : E →ₗ[𝕜] F) (k : ℕ) : (distSet T k).Nonempty :=
  ⟨_, 0, by rw [LinearMap.range_zero, finrank_bot]; exact Nat.zero_le k, rfl⟩

omit [FiniteDimensional 𝕜 F] in
private lemma distSet_bddBelow (T : E →ₗ[𝕜] F) (k : ℕ) : BddBelow (distSet T k) :=
  ⟨0, fun _ ⟨_, _, hr⟩ => hr ▸ norm_nonneg _⟩

/-- **The spectral norm is the largest singular value** (Trefethen–Bau, Theorem 5.3):
`‖T‖₂ = σ_0(T)`. -/
theorem opNorm_eq_singularValues_zero (T : E →ₗ[𝕜] F) :
    ‖T.toContinuousLinearMap‖ = T.singularValues 0 := by
  have h := eckartYoung_best_rank_approx_operator_norm T 0
  have hset : distSet T 0 = {‖T.toContinuousLinearMap‖} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, nonpos_iff_eq_zero,
      Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    constructor
    · rintro ⟨S, rfl, rfl⟩
      rw [sub_zero]
    · rintro rfl
      exact ⟨0, rfl, by rw [sub_zero]⟩
  rw [← h]
  change _ = sInf (distSet T 0)
  rw [hset, csInf_singleton]

/-- One half of Weyl's inequality: `σ_k(T + U) ≤ σ_k(T) + ‖U‖₂`. -/
theorem singularValues_add_le (T U : E →ₗ[𝕜] F) (k : ℕ) :
    (T + U).singularValues k ≤ T.singularValues k + ‖U.toContinuousLinearMap‖ := by
  rw [← eckartYoung_best_rank_approx_operator_norm (T + U) k,
    ← eckartYoung_best_rank_approx_operator_norm T k]
  change sInf (distSet (T + U) k) ≤ sInf (distSet T k) + _
  rw [← sub_le_iff_le_add]
  refine le_csInf (distSet_nonempty T k) ?_
  rintro _ ⟨S, hS, rfl⟩
  rw [sub_le_iff_le_add]
  refine (csInf_le (distSet_bddBelow (T + U) k) ⟨S, hS, rfl⟩).trans ?_
  have : (T + U - S).toContinuousLinearMap =
      (T - S).toContinuousLinearMap + U.toContinuousLinearMap := by
    rw [← map_add]; congr 1; abel
  rw [this]
  exact norm_add_le _ _

/-- **Weyl's inequality for singular values** (Golub–Van Loan, Section 8.6.1): singular values
are `1`-Lipschitz in the operator norm, `|σ_k(T) - σ_k(U)| ≤ ‖T - U‖₂`. -/
theorem abs_singularValues_sub_le (T U : E →ₗ[𝕜] F) (k : ℕ) :
    |T.singularValues k - U.singularValues k| ≤ ‖(T - U).toContinuousLinearMap‖ := by
  rw [abs_sub_le_iff]
  constructor
  · have := singularValues_add_le U (T - U) k
    rw [add_sub_cancel] at this
    linarith
  · have := singularValues_add_le T (U - T) k
    rw [add_sub_cancel] at this
    have hn : ‖(U - T).toContinuousLinearMap‖ = ‖(T - U).toContinuousLinearMap‖ := by
      rw [← neg_sub, map_neg, norm_neg]
    linarith

end MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

open scoped Matrix Matrix.Norms.Frobenius
open Matrix Filter Finset

namespace ProjLikeRetr.FixedRank

/-- Bridge: operator norm of `toEuclideanLin A` is at most the Frobenius norm.
Pointwise bound `‖A x‖₂ ≤ ‖A‖_F ‖x‖₂` by Cauchy–Schwarz on each row. -/
theorem opNorm_toEuclideanLin_le_frobenius {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ ‖A‖ := by
  classical
  -- Frobenius norm squared as entry sum
  have hF : ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin m, A i j ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin m, ‖A i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have h2 : ‖A‖ = Real.sqrt (∑ i : Fin n, ∑ j : Fin m, ‖A i j‖ ^ 2) := by
      rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
      congr 1
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [← Real.rpow_two]
    rw [h2, Real.sq_sqrt hnn]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Real.norm_eq_abs, sq_abs]
  -- pointwise bound
  have hpt : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖Matrix.toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ := by
    intro x
    have hx2 : ‖x‖ ^ 2 = ∑ j : Fin m, (x.ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_eq]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.norm_eq_abs, sq_abs]
    have hAx2 : ‖Matrix.toEuclideanLin A x‖ ^ 2
        = ∑ i : Fin n, (∑ j : Fin m, A i j * x.ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_eq]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
      apply Finset.sum_congr rfl
      intro i _
      have hcoord : (Matrix.toEuclideanLin A x).ofLp i = ∑ j : Fin m, A i j * x.ofLp j := by
        simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
      rw [hcoord, Real.norm_eq_abs, sq_abs]
    have hrow : ∀ i : Fin n, (∑ j : Fin m, A i j * x.ofLp j) ^ 2
        ≤ (∑ j : Fin m, A i j ^ 2) * (∑ j : Fin m, x.ofLp j ^ 2) := by
      intro i
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x.ofLp j)
      exact h
    have hsum : ∑ i : Fin n, (∑ j : Fin m, A i j * x.ofLp j) ^ 2
        ≤ (∑ i : Fin n, ∑ j : Fin m, A i j ^ 2) * (∑ j : Fin m, x.ofLp j ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hrow i
    have hle : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
      rw [hAx2, mul_pow, hF, hx2]
      exact hsum
    exact le_of_sq_le_sq hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) hpt

theorem sv_lipschitz_proved {n m : ℕ} (Xbar X : Matrix (Fin n) (Fin m) ℝ) (i : ℕ) (hi : 1 ≤ i) :
    |sv Xbar i - sv X i| ≤ ‖X - Xbar‖ := by
  classical
  have h1 := MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation.abs_singularValues_sub_le
    (Matrix.toEuclideanLin Xbar) (Matrix.toEuclideanLin X) (i - 1)
  -- (toEuclideanLin Xbar - toEuclideanLin X) = toEuclideanLin (Xbar - X); opNorm symmetric
  have hmap : Matrix.toEuclideanLin Xbar - Matrix.toEuclideanLin X
      = Matrix.toEuclideanLin (Xbar - X) := by
    ext v
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_sub]
  have hnorm : ‖(Matrix.toEuclideanLin Xbar - Matrix.toEuclideanLin X).toContinuousLinearMap‖
      ≤ ‖X - Xbar‖ := by
    rw [hmap]
    have h := opNorm_toEuclideanLin_le_frobenius (Xbar - X)
    have hneg : ‖Xbar - X‖ = ‖X - Xbar‖ := by rw [← neg_sub, norm_neg]
    rw [hneg] at h
    exact h
  unfold sv
  exact h1.trans hnorm

theorem gap_3_8_proved {n m : ℕ} (r : ℕ) (hr : 0 < r) (Xbar X : Matrix (Fin n) (Fin m) ℝ)
    (hXbar : Xbar ∈ rankSet r) (hX : ‖X - Xbar‖ < sv Xbar r / 2) :
    sv X (r + 1) < sv Xbar r / 2 ∧ sv Xbar r / 2 < sv X r := by
  classical
  have hrank : Xbar.rank = r := hXbar
  -- finrank of range of toEuclideanLin Xbar equals Matrix.rank
  have hfin : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin Xbar)) = r := by
    have hmaps : Matrix.toLin (PiLp.basisFun 2 ℝ (Fin m)) (PiLp.basisFun 2 ℝ (Fin n)) Xbar
        = Matrix.toEuclideanLin Xbar := by
      ext v i
      simp [Matrix.toEuclideanLin_apply, Matrix.toLin_apply, PiLp.basisFun_repr, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h := Matrix.rank_eq_finrank_range_toLin Xbar (PiLp.basisFun 2 ℝ (Fin n)) (PiLp.basisFun 2 ℝ (Fin m))
    rw [hmaps] at h
    rw [hrank] at h
    exact h.symm
  have hsv0 : sv Xbar (r + 1) = 0 := by
    unfold sv
    have : (r + 1) - 1 = r := by omega
    rw [this]
    exact (LinearMap.singularValues_eq_zero_iff_le_finrank_range (Matrix.toEuclideanLin Xbar)).mpr (le_of_eq hfin)
  constructor
  · have h := sv_lipschitz_proved Xbar X (r + 1) (by omega)
    rw [hsv0] at h
    have habs := (abs_sub_le_iff.mp h).1
    have hnn : 0 ≤ sv X (r + 1) := by
      unfold sv; exact LinearMap.singularValues_nonneg _ _
    rw [zero_sub] at habs
    linarith [abs_le.mp h]
  · have h := sv_lipschitz_proved Xbar X r hr
    have habs := (abs_sub_le_iff.mp h).1
    linarith

end ProjLikeRetr.FixedRank



open scoped Matrix Matrix.Norms.Frobenius
namespace Matrix

variable {m n K : Type*} [Fintype n] [Field K]

/-- **Subadditivity of matrix rank.** `rank (A + B) ≤ rank A + rank B` for matrices over a field
with finitely many columns (Horn–Johnson, *Matrix Analysis*, §0.4.5). -/
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Negation does not change the rank. -/
theorem rank_neg (A : Matrix m n K) : (-A).rank = A.rank := by
  have h : (-A).mulVecLin = -A.mulVecLin := by
    ext x i
    simp
  rw [Matrix.rank, Matrix.rank, h, LinearMap.range_neg]

/-- `rank (A - B) ≤ rank A + rank B`. -/
theorem rank_sub_le (A B : Matrix m n K) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg, ← rank_neg B]
  exact rank_add_le A (-B)

/-- Reverse triangle inequality for rank: `rank A ≤ rank B + rank (A - B)`. -/
theorem rank_le_rank_add_rank_sub (A B : Matrix m n K) : A.rank ≤ B.rank + (A - B).rank := by
  simpa using rank_add_le B (A - B)

/-- The rank of a finite sum of matrices is at most the sum of their ranks. -/
theorem rank_sum_le {ι : Type*} (s : Finset ι) (M : ι → Matrix m n K) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- A sum of matrices of rank at most one has rank at most the number of summands. -/
theorem rank_sum_le_card {ι : Type*} (s : Finset ι) (M : ι → Matrix m n K)
    (h : ∀ i ∈ s, (M i).rank ≤ 1) : (∑ i ∈ s, M i).rank ≤ s.card := by
  refine (rank_sum_le s M).trans ?_
  simpa using Finset.sum_le_sum h

end Matrix

end


namespace Matrix.EckartYoungFrobenius

open scoped Matrix.Norms.Frobenius

variable {m n : ℕ}

/-- Right singular vectors of `A`: an orthonormal eigenbasis of `Aᵀ A`, ordered so that the
`i`-th vector has eigenvalue `σᵢ²` with `σ₀ ≥ σ₁ ≥ ⋯` the singular values. -/
noncomputable def rightSingularBasis (A : Matrix (Fin m) (Fin n) ℝ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Matrix.toEuclideanLin A).isSymmetric_adjoint_comp_self.eigenvectorBasis
    finrank_euclideanSpace_fin

/-- The rank-`k` truncated singular value decomposition `A Vₖ Vₖᵀ = ∑_{i<k} σᵢ uᵢ vᵢᵀ`,
where `Vₖ` collects the first `k` right singular vectors. -/
noncomputable def truncSVD (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  A * ∑ i : Fin n with i.val < k,
    vecMulVec ⇑(rightSingularBasis A i) ⇑(rightSingularBasis A i)

/-- A sum of matrices of rank at most one has rank at most the number of summands. -/
private theorem rank_sum_bound {a b : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin a) (Fin b) ℝ) (h : ∀ i ∈ s, (M i).rank ≤ 1) :
    (∑ i ∈ s, M i).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (Matrix.rank_add_le _ _).trans
      (by have := h i (Finset.mem_insert_self i s)
          have := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
          omega)

/-- The squared Frobenius norm is the sum of the squared entries. -/
private theorem frobenius_sq_entries {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- The squared Frobenius norm is `∑ⱼ ‖M uⱼ‖²` over any orthonormal basis `u`. -/
private theorem frobenius_sq_basis {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (u : OrthonormalBasis (Fin b) ℝ (EuclideanSpace ℝ (Fin b))) :
    ‖M‖ ^ 2 = ∑ j, ‖Matrix.toEuclideanLin M (u j)‖ ^ 2 := by
  classical
  let T := Matrix.toEuclideanLin M
  have ht (v : OrthonormalBasis (Fin b) ℝ (EuclideanSpace ℝ (Fin b))) :
      (T.adjoint ∘ₗ T).trace ℝ _ = ∑ j, ‖T (v j)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ v]
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [← ht u, ht (EuclideanSpace.basisFun (Fin b) ℝ), frobenius_sq_entries]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]

/-- The outer product `u vᵀ` maps `x` to `⟪v, x⟫ u`. -/
private theorem outer_action {b : ℕ} (u v x : EuclideanSpace ℝ (Fin b)) :
    Matrix.toEuclideanLin (vecMulVec ⇑u ⇑v) x = (inner ℝ v x) • u := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec,
    PiLp.inner_apply, Finset.mul_sum, mul_assoc, mul_comm]

/-- The truncated SVD agrees with `A` on the first `k` right singular vectors and kills the
others. -/
private theorem trunc_action {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (k : ℕ) (j : Fin b) :
    Matrix.toEuclideanLin (truncSVD A k) (rightSingularBasis A j) =
      if j.val < k then Matrix.toEuclideanLin A (rightSingularBasis A j) else 0 := by
  classical
  have hp :
      Matrix.toEuclideanLin (∑ i : Fin b with i.val < k,
        vecMulVec ⇑(rightSingularBasis A i) ⇑(rightSingularBasis A i))
        (rightSingularBasis A j) =
          if j.val < k then rightSingularBasis A j else 0 := by
    simp only [map_sum, LinearMap.sum_apply, outer_action,
      OrthonormalBasis.inner_eq_ite, ite_smul, one_smul, zero_smul]
    simp
  simp only [truncSVD, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply]
  rw [hp]
  split_ifs <;> simp

/-- `‖A vⱼ‖² = σⱼ²` for the right singular vectors. -/
private theorem singular_energy {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (j : Fin b) :
    ‖Matrix.toEuclideanLin A (rightSingularBasis A j)‖ ^ 2 =
      (Matrix.toEuclideanLin A).singularValues j ^ 2 := by
  rw [(Matrix.toEuclideanLin A).sq_singularValues_fin finrank_euclideanSpace_fin]
  rw [← real_inner_self_eq_norm_sq,
    ← LinearMap.adjoint_inner_left (Matrix.toEuclideanLin A)]
  change inner ℝ (((Matrix.toEuclideanLin A).adjoint ∘ₗ Matrix.toEuclideanLin A)
    (rightSingularBasis A j)) (rightSingularBasis A j) = _
  rw [rightSingularBasis, LinearMap.IsSymmetric.apply_eigenvectorBasis]
  simp [inner_smul_left]

/-- A tail sum over `Fin b` as a sum over `Finset.Ico k b`. -/
private theorem fin_tail_sum (b k : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin b with k ≤ i.val, f i.val) = ∑ i ∈ Finset.Ico k b, f i := by
  classical
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    refine ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, ?_, rfl⟩
    simp [(Finset.mem_Ico.mp hj).1]
  · intro i _
    rfl

/-- `∑ⱼ ‖T wⱼ‖²` through the adjoint and the standard basis. -/
private theorem energy_adjoint {a b r : ℕ}
    (T : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin a))
    (w : Fin r → EuclideanSpace ℝ (Fin b)) :
    (∑ j, ‖T (w j)‖ ^ 2) =
      ∑ i, ∑ j, (inner ℝ (w j) (T.adjoint (EuclideanSpace.basisFun (Fin a) ℝ i))) ^ 2 := by
  calc
    _ = ∑ j, ∑ i, (inner ℝ (w j)
        (T.adjoint (EuclideanSpace.basisFun (Fin a) ℝ i))) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← (EuclideanSpace.basisFun (Fin a) ℝ).sum_sq_inner_right]
      apply Finset.sum_congr rfl
      intro i _
      rw [← T.adjoint_inner_left, real_inner_comm]
    _ = _ := Finset.sum_comm

/-- Bessel: `∑ⱼ ‖M wⱼ‖² ≤ ‖M‖²` for an orthonormal family `w`. -/
private theorem orthonormal_energy_le {a b r : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (w : Fin r → EuclideanSpace ℝ (Fin b)) (hw : Orthonormal ℝ w) :
    (∑ j, ‖Matrix.toEuclideanLin M (w j)‖ ^ 2) ≤ ‖M‖ ^ 2 := by
  rw [energy_adjoint]
  calc
    _ ≤ ∑ i, ‖(Matrix.toEuclideanLin M).adjoint
        (EuclideanSpace.basisFun (Fin a) ℝ i)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa using hw.sum_inner_products_le
        ((Matrix.toEuclideanLin M).adjoint (EuclideanSpace.basisFun (Fin a) ℝ i))
    _ = ∑ j, ‖Matrix.toEuclideanLin M (EuclideanSpace.basisFun (Fin b) ℝ j)‖ ^ 2 := by
      conv_rhs => rw [energy_adjoint]
      simp only [OrthonormalBasis.sum_sq_inner_right]
    _ = ‖M‖ ^ 2 := (frobenius_sq_basis M (EuclideanSpace.basisFun (Fin b) ℝ)).symm

/-- `‖A x‖² = ∑ᵢ σᵢ² ⟪vᵢ, x⟫²` in the right singular basis. -/
private theorem spectral_energy {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (x : EuclideanSpace ℝ (Fin b)) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 =
      ∑ i : Fin b, (Matrix.toEuclideanLin A).singularValues i ^ 2 *
        (inner ℝ (rightSingularBasis A i) x) ^ 2 := by
  let T := Matrix.toEuclideanLin A
  let v := rightSingularBasis A
  have h : (T.adjoint ∘ₗ T) x =
      ∑ i, (inner ℝ (v i) x) • (T.adjoint ∘ₗ T) (v i) := by
    simpa only [map_sum, map_smul] using
      congrArg (T.adjoint ∘ₗ T) (v.sum_repr' x).symm
  have hn : ‖T x‖ ^ 2 = inner ℝ ((T.adjoint ∘ₗ T) x) x := by
    rw [LinearMap.comp_apply, T.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rw [hn, h, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left]
  change _ * inner ℝ ((T.adjoint ∘ₗ T)
    (T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin i)) x = _
  rw [LinearMap.IsSymmetric.apply_eigenvectorBasis, inner_smul_left,
    ← T.sq_singularValues_fin finrank_euclideanSpace_fin]
  simp only [RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq]
  change inner ℝ (v i) x * (T.singularValues i ^ 2 * inner ℝ (v i) x) =
    T.singularValues i ^ 2 * (inner ℝ (v i) x) ^ 2
  ring

/-- For `k < b`, decreasing nonnegative `d` and weights `cᵢ ≤ 1` of total at least `b - k`,
`∑_{i ≥ k} dᵢ + ∑_{i < k} (dᵢ - dₖ) cᵢ ≤ ∑ dᵢ cᵢ`. -/
private theorem weighted_tail_gap_le {b : ℕ} (k : ℕ) (hk : k < b)
    (d c : Fin b → ℝ) (hd : Antitone d) (hd0 : ∀ i, 0 ≤ d i) (hc1 : ∀ i, c i ≤ 1)
    (hc : (b - k : ℕ) ≤ ∑ i, c i) :
    (∑ i : Fin b with k ≤ i.val, d i) + ∑ i : Fin b with i.val < k, (d i - d ⟨k, hk⟩) * c i ≤
      ∑ i, d i * c i := by
  classical
  let t : ℝ := d ⟨k, hk⟩
  have hcount : (∑ i : Fin b, if k ≤ i.val then (1 : ℝ) else 0) = (b - k : ℕ) := by
    rw [← Finset.sum_filter]
    exact (fin_tail_sum b k (fun _ => 1)).trans (by simp)
  have hi (i : Fin b) :
      t * (c i - if k ≤ i.val then 1 else 0) + (if i.val < k then (d i - t) * c i else 0) ≤
        d i * c i - if k ≤ i.val then d i else 0 := by
    by_cases h : k ≤ i.val
    · have horder : d i ≤ t := hd h
      have := mul_le_mul_of_nonpos_right horder (sub_nonpos.mpr (hc1 i))
      simp only [if_pos h, if_neg (Nat.not_lt.mpr h)]
      nlinarith
    · simp only [if_neg h, if_pos (Nat.lt_of_not_ge h)]
      linarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  rw [hcount, ← Finset.sum_filter, ← Finset.sum_filter] at hs
  have ht : 0 ≤ t := hd0 ⟨k, hk⟩
  have := mul_nonneg ht (sub_nonneg.mpr hc)
  linarith

/-- The squared singular values `σᵢ²`, `i < n`, are nonincreasing. -/
private theorem antitone_sq_singularValues (A : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (fun i : Fin n => (Matrix.toEuclideanLin A).singularValues i ^ 2) := by
  intro i j hij
  change (Matrix.toEuclideanLin A).singularValues j ^ 2 ≤
    (Matrix.toEuclideanLin A).singularValues i ^ 2
  rw [(Matrix.toEuclideanLin A).sq_singularValues_fin finrank_euclideanSpace_fin,
    (Matrix.toEuclideanLin A).sq_singularValues_fin finrank_euclideanSpace_fin]
  exact (Matrix.toEuclideanLin A).isSymmetric_adjoint_comp_self.eigenvalues_antitone
    finrank_euclideanSpace_fin hij

/-- The weights behind both halves of Eckart–Young. Let `B` have rank at most `k` and let `z`
run over an orthonormal basis of the kernel of `B`, which has dimension at least `n - k`. The
weights `cᵢ = ∑ⱼ ⟪vᵢ, zⱼ⟫²` of the right singular vectors `vᵢ` of `A` lie in `[0, 1]`, total at
least `n - k`, and satisfy `∑ᵢ σᵢ² cᵢ ≤ ‖A - B‖²`; a weight vanishes only if its singular
vector is orthogonal to the kernel of `B`. -/
private theorem exists_kernel_weights (A : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (hB : B.rank ≤ k) :
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≤ 1) ∧ ((n - k : ℕ) : ℝ) ≤ ∑ i, c i ∧
      ∑ i : Fin n, (Matrix.toEuclideanLin A).singularValues i ^ 2 * c i ≤ ‖A - B‖ ^ 2 ∧
      n - k ≤ Module.finrank ℝ (Matrix.toEuclideanLin B).ker ∧
      ∀ i, c i = 0 → ∀ x ∈ (Matrix.toEuclideanLin B).ker,
        inner ℝ (rightSingularBasis A i) x = 0 := by
  classical
  let W := (Matrix.toEuclideanLin B).ker
  let w := stdOrthonormalBasis ℝ W
  let z : Fin (Module.finrank ℝ W) → EuclideanSpace ℝ (Fin n) := fun j => w j
  have hz : Orthonormal ℝ z := w.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have hBz (j : Fin (Module.finrank ℝ W)) : Matrix.toEuclideanLin B (z j) = 0 :=
    (w j).property
  have hbound : (∑ j, ‖Matrix.toEuclideanLin A (z j)‖ ^ 2) ≤ ‖A - B‖ ^ 2 := by
    convert orthonormal_energy_le (A - B) z hz using 1
    apply Finset.sum_congr rfl
    intro j _
    simp [map_sub, LinearMap.sub_apply, hBz]
  let c : Fin n → ℝ := fun i => ∑ j, (inner ℝ (rightSingularBasis A i) (z j)) ^ 2
  have hc0 (i : Fin n) : 0 ≤ c i :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc1 (i : Fin n) : c i ≤ 1 := by
    simpa [c, real_inner_comm] using hz.sum_inner_products_le (rightSingularBasis A i)
  have hcsum : (∑ i, c i) = (Module.finrank ℝ W : ℝ) := by
    dsimp [c]
    rw [Finset.sum_comm]
    simp only [OrthonormalBasis.sum_sq_inner_right]
    have hn (j : Fin (Module.finrank ℝ W)) : ‖z j‖ = 1 := w.norm_eq_one j
    simp [hn]
  have hrank : Module.finrank ℝ (Matrix.toEuclideanLin B).range = B.rank := by
    exact (B.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm
  have hdim : n - k ≤ Module.finrank ℝ W := by
    have hn := (Matrix.toEuclideanLin B).finrank_range_add_finrank_ker
    rw [hrank, finrank_euclideanSpace_fin] at hn
    dsimp [W]
    omega
  have hs : (∑ j, ‖Matrix.toEuclideanLin A (z j)‖ ^ 2) =
      ∑ i : Fin n, (Matrix.toEuclideanLin A).singularValues i ^ 2 * c i := by
    simp_rw [spectral_energy]
    rw [Finset.sum_comm]
    simp only [c, Finset.mul_sum]
  refine ⟨c, hc0, hc1, ?_, hs ▸ hbound, hdim, ?_⟩
  · rw [hcsum]
    exact_mod_cast hdim
  · intro i hi x hx
    have hzi (j : Fin (Module.finrank ℝ W)) : inner ℝ (rightSingularBasis A i) (z j) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
        (inner ℝ (rightSingularBasis A i) (z j)))).mp hi j (Finset.mem_univ j)
      exact (pow_eq_zero_iff two_ne_zero).mp h
    have hx' : x = ∑ j, inner ℝ (z j) x • z j := by
      have h := congrArg Subtype.val (w.sum_repr' ⟨x, hx⟩)
      simpa [z] using h.symm
    rw [hx', inner_sum]
    simp [inner_smul_right, hzi]

/-- The truncated SVD has rank at most `k`. -/
theorem rank_truncSVD_le (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : (truncSVD A k).rank ≤ k := by
  classical
  unfold truncSVD
  refine (Matrix.rank_mul_le_right _ _).trans ((rank_sum_bound _ _ ?_).trans ?_)
  · intro i _
    exact Matrix.rank_vecMulVec_le _ _
  · calc
      (Finset.univ.filter fun i : Fin n => i.val < k).card ≤ (Finset.range k).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun i _ j _ hij => Fin.ext hij)
      _ = k := Finset.card_range k

/-- The squared Frobenius error of the truncated SVD is the sum of the discarded squared
singular values. -/
theorem frobenius_sub_truncSVD_sq (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ‖A - truncSVD A k‖ ^ 2 =
      ∑ i ∈ Finset.Ico k n, (Matrix.toEuclideanLin A).singularValues i ^ 2 := by
  classical
  rw [frobenius_sq_basis _ (rightSingularBasis A)]
  have he (j : Fin n) :
      ‖Matrix.toEuclideanLin (A - truncSVD A k) (rightSingularBasis A j)‖ ^ 2 =
        if k ≤ j.val then (Matrix.toEuclideanLin A).singularValues j ^ 2 else 0 := by
    simp only [map_sub, LinearMap.sub_apply, trunc_action]
    by_cases h : j.val < k
    · simp [h, not_le.mpr h]
    · simp [h, Nat.le_of_not_gt h, singular_energy]
  simp_rw [he]
  rw [← Finset.sum_filter]
  exact fin_tail_sum n k (fun i => (Matrix.toEuclideanLin A).singularValues i ^ 2)

/-- **Eckart–Young (Frobenius norm).** Every matrix of rank at most `k` has squared Frobenius
distance from `A` at least the sum of the discarded squared singular values. -/
theorem sum_sq_singularValues_le_frobenius_sub_sq (A : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (hB : B.rank ≤ k) :
    ∑ i ∈ Finset.Ico k n, (Matrix.toEuclideanLin A).singularValues i ^ 2 ≤ ‖A - B‖ ^ 2 := by
  classical
  by_cases hk : n ≤ k
  · rw [Finset.Ico_eq_empty_of_le hk, Finset.sum_empty]
    positivity
  have hkn : k < n := Nat.lt_of_not_ge hk
  obtain ⟨c, hc0, hc1, hc, hbound, -, -⟩ := exists_kernel_weights A B hB
  have hgap := weighted_tail_gap_le k hkn _ c (antitone_sq_singularValues A)
    (fun _ => sq_nonneg _) hc1 hc
  have hgap0 : 0 ≤ ∑ i : Fin n with i.val < k,
      ((Matrix.toEuclideanLin A).singularValues i ^ 2 -
        (Matrix.toEuclideanLin A).singularValues k ^ 2) * c i := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr ?_) (hc0 i)
    exact antitone_sq_singularValues A
      (show i ≤ ⟨k, hkn⟩ from Nat.le_of_lt (Finset.mem_filter.mp hi).2)
  rw [← fin_tail_sum n k (fun i => (Matrix.toEuclideanLin A).singularValues i ^ 2)]
  linarith

/-- **Eckart–Young, best-approximation form.** The truncated SVD is a best rank-`k` approximation
of `A` in the Frobenius norm: the least squared distance from `A` to a matrix of rank at most `k`
is `∑_{k ≤ i < n} σᵢ²`, attained by `truncSVD A k`. -/
theorem isLeast_frobenius_sub_sq (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    IsLeast {r | ∃ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k ∧ r = ‖A - B‖ ^ 2}
      (∑ i ∈ Finset.Ico k n, (Matrix.toEuclideanLin A).singularValues i ^ 2) := by
  refine ⟨⟨truncSVD A k, rank_truncSVD_le A k, (frobenius_sub_truncSVD_sq A k).symm⟩, ?_⟩
  rintro r ⟨B, hB, rfl⟩
  exact sum_sq_singularValues_le_frobenius_sub_sq A B hB

/-- **Eckart–Young, uniqueness.** Let the `k`-th singular value of `A` be strictly smaller than
each earlier one, `σₖ < σᵢ` for `i < k` (for `k ≥ 1`, the gap `σₖ < σₖ₋₁`, counting from `σ₀`).
Then the truncated SVD `truncSVD A k` is the only matrix of rank at most `k` whose squared
Frobenius distance from `A` is at most `∑_{k ≤ i < n} σᵢ²`: it is the unique best rank-`k`
approximation of `A` in the Frobenius norm.

Proof: the kernel weights of a best approximation `B` leave no mass on the first `k` right
singular vectors, so the kernel of `B` is spanned by the others, and `B` agrees with `A` on the
first `k`. -/
theorem eq_truncSVD_of_frobenius_sub_sq_le (A : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hgap : ∀ i < k, (Matrix.toEuclideanLin A).singularValues k <
      (Matrix.toEuclideanLin A).singularValues i)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.rank ≤ k)
    (hle : ‖A - B‖ ^ 2 ≤
      ∑ i ∈ Finset.Ico k n, (Matrix.toEuclideanLin A).singularValues i ^ 2) :
    B = truncSVD A k := by
  classical
  by_cases hk : n ≤ k
  · rw [Finset.Ico_eq_empty_of_le hk, Finset.sum_empty] at hle
    have hT := frobenius_sub_truncSVD_sq A k
    rw [Finset.Ico_eq_empty_of_le hk, Finset.sum_empty] at hT
    have hB' : A - B = 0 :=
      norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm hle (sq_nonneg _)))
    have hT' : A - truncSVD A k = 0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hT)
    rw [sub_eq_zero] at hB' hT'
    rw [← hB', ← hT']
  have hkn : k < n := Nat.lt_of_not_ge hk
  obtain ⟨c, hc0, hc1, hc, hbound, hdim, horth⟩ := exists_kernel_weights A B hB
  have hgapsum := weighted_tail_gap_le k hkn _ c (antitone_sq_singularValues A)
    (fun _ => sq_nonneg _) hc1 hc
  rw [fin_tail_sum n k (fun i => (Matrix.toEuclideanLin A).singularValues i ^ 2)] at hgapsum
  -- The weights of the first `k` right singular vectors vanish.
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
      0 ≤ ((Matrix.toEuclideanLin A).singularValues i ^ 2 -
        (Matrix.toEuclideanLin A).singularValues k ^ 2) * c i := by
    intro i hi
    refine mul_nonneg (sub_nonneg.mpr ?_) (hc0 i)
    exact antitone_sq_singularValues A
      (show i ≤ ⟨k, hkn⟩ from Nat.le_of_lt (Finset.mem_filter.mp hi).2)
  have hsum0 : ∑ i : Fin n with i.val < k,
      ((Matrix.toEuclideanLin A).singularValues i ^ 2 -
        (Matrix.toEuclideanLin A).singularValues k ^ 2) * c i = 0 :=
    le_antisymm (by change _ + _ ≤ _ at hgapsum; linarith) (Finset.sum_nonneg hterm)
  have hhead0 (i : Fin n) (hi : i.val < k) : c i = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum0 i (by simp [hi])
    have hpos : 0 < (Matrix.toEuclideanLin A).singularValues i ^ 2 -
        (Matrix.toEuclideanLin A).singularValues k ^ 2 := by
      have h1 := hgap i hi
      have h0 := (Matrix.toEuclideanLin A).singularValues_nonneg k
      nlinarith
    exact (mul_eq_zero.mp h).resolve_left hpos.ne'
  -- So the kernel of `B` is the span of the other right singular vectors.
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range fun i : {i : Fin n // k ≤ i.val} => rightSingularBasis A i)
  have hWV : (Matrix.toEuclideanLin B).ker ≤ V := by
    intro x hx
    rw [← (rightSingularBasis A).sum_repr' x]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i.val < k
    · rw [horth i (hhead0 i hi) x hx, zero_smul]
      exact V.zero_mem
    · exact V.smul_mem _ (Submodule.subset_span ⟨⟨i, Nat.le_of_not_gt hi⟩, rfl⟩)
  have hVdim : Module.finrank ℝ V ≤ n - k := by
    refine (finrank_range_le_card _).trans (le_of_eq ?_)
    have h := fin_tail_sum n k (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at h
    rw [Fintype.card_subtype]
    exact_mod_cast h
  have hWeq := Submodule.eq_of_le_of_finrank_le hWV (hVdim.trans hdim)
  have htail (j : Fin n) (hj : k ≤ j.val) :
      Matrix.toEuclideanLin B (rightSingularBasis A j) = 0 := by
    have h : rightSingularBasis A j ∈ (Matrix.toEuclideanLin B).ker :=
      hWeq ▸ Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    exact h
  -- And `B` agrees with `A` on the first `k` right singular vectors.
  let e : Fin n → ℝ := fun j =>
    ‖Matrix.toEuclideanLin (A - B) (rightSingularBasis A j)‖ ^ 2 -
      if k ≤ j.val then (Matrix.toEuclideanLin A).singularValues j ^ 2 else 0
  have he0 (j : Fin n) : 0 ≤ e j := by
    by_cases hj : k ≤ j.val
    · simp [e, hj, map_sub, LinearMap.sub_apply, htail j hj, singular_energy]
    · simp only [e, if_neg hj, sub_zero]
      positivity
  have hesum : ∑ j, e j ≤ 0 := by
    simp only [e, Finset.sum_sub_distrib]
    rw [← frobenius_sq_basis (A - B) (rightSingularBasis A), ← Finset.sum_filter,
      fin_tail_sum n k (fun i => (Matrix.toEuclideanLin A).singularValues i ^ 2)]
    linarith
  have hhead (j : Fin n) (hj : j.val < k) :
      Matrix.toEuclideanLin B (rightSingularBasis A j) =
        Matrix.toEuclideanLin A (rightSingularBasis A j) := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => he0 j)).mp
      (le_antisymm hesum (Finset.sum_nonneg fun j _ => he0 j)) j (Finset.mem_univ j)
    simp only [e, if_neg (Nat.not_le.mpr hj), sub_zero] at h
    have h' := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h'
    exact h'.symm
  apply Matrix.toEuclideanLin.injective
  refine (rightSingularBasis A).toBasis.ext fun j => ?_
  rw [OrthonormalBasis.coe_toBasis, trunc_action]
  split_ifs with hj
  · exact hhead j hj
  · exact htail j (Nat.le_of_not_gt hj)

/-- The squared Frobenius norm of a finite real matrix. -/
def frobSq (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

/-- The squared Frobenius norm is the square of Mathlib's Frobenius norm. -/
theorem frobSq_eq_norm_sq (A : Matrix (Fin m) (Fin n) ℝ) : frobSq A = ‖A‖ ^ 2 :=
  (frobenius_sq_entries A).symm

/-- The singular values of a real matrix, as a finitely supported sequence
(zero-indexed, nonincreasing). -/
noncomputable def singularSeq (A : Matrix (Fin m) (Fin n) ℝ) : ℕ →₀ ℝ :=
  (Matrix.toEuclideanLin A).singularValues

/-- The sum of squared singular values beyond the `k`-th. -/
noncomputable def singularTailSq (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : ℝ :=
  (singularSeq A).sum fun j s => if k ≤ j then s ^ 2 else 0

theorem singularTailSq_eq_sum_Ico (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    singularTailSq A k =
      ∑ j ∈ Finset.Ico k n, ((Matrix.toEuclideanLin A).singularValues j) ^ 2 := by
  classical
  have hle : Module.finrank ℝ (Matrix.toEuclideanLin A).range ≤ n := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin A)
    rw [finrank_euclideanSpace_fin] at h
    omega
  have hsupp : (Matrix.toEuclideanLin A).singularValues.support ⊆ Finset.range n := by
    rw [LinearMap.support_singularValues]
    exact Finset.range_subset.mpr fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le hx hle)
  have h1 : singularTailSq A k =
      ∑ j ∈ Finset.range n,
        (if k ≤ j then ((Matrix.toEuclideanLin A).singularValues j) ^ 2 else 0) := by
    rw [singularTailSq, singularSeq, Finsupp.sum]
    refine Finset.sum_subset hsupp fun j _ hj => ?_
    by_cases hkj : k ≤ j
    · rw [if_pos hkj, Finsupp.notMem_support_iff.mp hj]
      norm_num
    · rw [if_neg hkj]
  have hfilter : (Finset.range n).filter (fun j => k ≤ j) = Finset.Ico k n := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h1, ← Finset.sum_filter, hfilter]

/-- **Eckart–Young, Frobenius lower bound.** Every matrix of rank at most `k`
approximates `A` with squared Frobenius error at least the singular tail. -/
theorem singularTailSq_le_frobSq_sub (A G : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hG : G.rank ≤ k) :
    singularTailSq A k ≤ frobSq (A - G) := by
  rw [singularTailSq_eq_sum_Ico, frobSq_eq_norm_sq]
  exact sum_sq_singularValues_le_frobenius_sub_sq A G hG

/-- **Eckart–Young, attainment.** For a real `m × n` matrix `A` and `k : ℕ`, some real
`m × n` matrix `G` of rank at most `k` (a truncated singular value decomposition of `A`) has
`frobSq (A - G) = singularTailSq A k = ∑_{j ≥ k} σ_j(A) ^ 2`, where `σ_0(A) ≥ σ_1(A) ≥ ⋯` are
the singular values of `A`. -/
theorem exists_rank_le_frobSq_sub_eq (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ∃ G : Matrix (Fin m) (Fin n) ℝ, G.rank ≤ k ∧ frobSq (A - G) = singularTailSq A k :=
  ⟨truncSVD A k, rank_truncSVD_le A k, by
    rw [frobSq_eq_norm_sq, frobenius_sub_truncSVD_sq, singularTailSq_eq_sum_Ico]⟩

/-- **Eckart–Young, the tail is the minimum squared Frobenius error.** For a real `m × n`
matrix `A` and `k : ℕ`, the least value of `frobSq (A - G)`, the squared Frobenius norm of
`A - G`, over real `m × n` matrices `G` of rank at most `k` is
`singularTailSq A k = ∑_{j ≥ k} σ_j(A) ^ 2`, where `σ_0(A) ≥ σ_1(A) ≥ ⋯` are the singular values
of `A`. -/
theorem isLeast_frobSq_sub (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    IsLeast {x : ℝ | ∃ G : Matrix (Fin m) (Fin n) ℝ, G.rank ≤ k ∧ x = frobSq (A - G)}
      (singularTailSq A k) := by
  obtain ⟨G, hG, hEq⟩ := exists_rank_le_frobSq_sub_eq A k
  refine ⟨⟨G, hG, hEq.symm⟩, ?_⟩
  rintro _ ⟨G', hG', rfl⟩
  exact singularTailSq_le_frobSq_sub A G' hG'

/-- Rank-zero case: the squared Frobenius norm is the sum of all squared singular
values. -/
theorem frobSq_eq_sum_sq_singularSeq (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq A = (singularSeq A).sum fun _ s => s ^ 2 := by
  have h0 : truncSVD A 0 = 0 := by
    rw [truncSVD]
    simp
  conv_lhs => rw [frobSq_eq_norm_sq, ← sub_zero A, ← h0, frobenius_sub_truncSVD_sq A 0,
    ← singularTailSq_eq_sum_Ico A 0, singularTailSq]
  exact Finsupp.sum_congr fun j _ => by rw [if_pos (Nat.zero_le j)]

/-- **Whitening form.** For invertible `P` and `Q`, optimizing the weighted
squared error `‖P (A - G) Q‖_F²` over `G` of rank at most `k` has minimum the
singular tail of the whitened matrix `P * A * Q`. -/
theorem isLeast_frobSq_whitened (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (P : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    IsLeast {x : ℝ | ∃ G : Matrix (Fin m) (Fin n) ℝ, G.rank ≤ k ∧
        x = frobSq (P * (A - G) * Q)} (singularTailSq (P * A * Q) k) := by
  classical
  have hrank : ∀ G : Matrix (Fin m) (Fin n) ℝ, (P * G * Q).rank = G.rank := fun G => by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det Q (P * G) hQ,
      Matrix.rank_mul_eq_right_of_isUnit_det P G hP]
  have hset : {x : ℝ | ∃ G : Matrix (Fin m) (Fin n) ℝ, G.rank ≤ k ∧
        x = frobSq (P * (A - G) * Q)} =
      {x : ℝ | ∃ G' : Matrix (Fin m) (Fin n) ℝ, G'.rank ≤ k ∧
        x = frobSq (P * A * Q - G')} := by
    ext x
    constructor
    · rintro ⟨G, hG, rfl⟩
      refine ⟨P * G * Q, by rwa [hrank G], ?_⟩
      rw [Matrix.mul_sub, Matrix.sub_mul]
    · rintro ⟨G', hG', rfl⟩
      refine ⟨P⁻¹ * G' * Q⁻¹, ?_, ?_⟩
      · have h1 : (P⁻¹ * G' * Q⁻¹).rank = G'.rank := by
          rw [Matrix.rank_mul_eq_left_of_isUnit_det Q⁻¹ (P⁻¹ * G')
              (Matrix.isUnit_nonsing_inv_det _ hQ),
            Matrix.rank_mul_eq_right_of_isUnit_det P⁻¹ G'
              (Matrix.isUnit_nonsing_inv_det _ hP)]
        rwa [h1]
      · have key : P * (A - P⁻¹ * G' * Q⁻¹) * Q = P * A * Q - G' := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
          congr 1
          calc P * (P⁻¹ * G' * Q⁻¹) * Q = (P * P⁻¹) * G' * (Q⁻¹ * Q) := by
                simp only [Matrix.mul_assoc]
            _ = G' := by
                rw [Matrix.mul_nonsing_inv _ hP, Matrix.nonsing_inv_mul _ hQ,
                  Matrix.one_mul, Matrix.mul_one]
        rw [key]
  rw [hset]
  exact isLeast_frobSq_sub (P * A * Q) k

end Matrix.EckartYoungFrobenius

open scoped Matrix Matrix.Norms.Frobenius
open Matrix Filter Finset

namespace ProjLikeRetr.FixedRank

theorem adjoint_comp_toEuclideanLin {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    (Matrix.toEuclideanLin X).adjoint ∘ₗ (Matrix.toEuclideanLin X)
      = Matrix.toEuclideanLin (Xᵀ * X) := by
  classical
  have h1 : Xᴴ = Xᵀ := by ext i j; simp [Matrix.conjTranspose]
  have h2 : Matrix.toEuclideanLin (Xᵀ * X)
      = (Matrix.toEuclideanLin Xᵀ) ∘ₗ (Matrix.toEuclideanLin X) :=
    Matrix.toLpLin_mul_same 2 Xᵀ X
  rw [h2, ← h1, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

theorem isHermitian_transpose_mul_self {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    (Xᵀ * X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul]
  have h : Xᴴ = Xᵀ := by ext i j; simp [Matrix.conjTranspose]
  have h2 : (Xᵀ)ᴴ = X := by ext i j; simp [Matrix.conjTranspose]
  rw [h, h2]

theorem charpoly_toEuclideanLin {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M.charpoly = (Matrix.toEuclideanLin M).charpoly := by
  have h : (Matrix.toLin (PiLp.basisFun 2 ℝ (Fin m)) (PiLp.basisFun 2 ℝ (Fin m)) M)
      = Matrix.toEuclideanLin M := by
    ext v i
    simp [Matrix.toEuclideanLin_apply, Matrix.toLin_apply, PiLp.basisFun_repr, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← h, Matrix.charpoly_toLin]


theorem ofFn_apply_of_eq {a b : ℕ} (f : Fin a → ℝ) (g : Fin b → ℝ) (h : List.ofFn f = List.ofFn g)
    (j : Fin a) (hj2 : j.val < b) : f j = g ⟨j.val, hj2⟩ := by
  have hget := congrArg (fun l : List ℝ => l[j.val]?) h
  have e1 : (List.ofFn f)[j.val]? = some (f j) := by
    rw [List.getElem?_eq_getElem (by simp [j.isLt] : j.val < (List.ofFn f).length)]
    simp
  have e2 : (List.ofFn g)[j.val]? = some (g ⟨j.val, hj2⟩) := by
    rw [List.getElem?_eq_getElem (by simp [hj2] : j.val < (List.ofFn g).length)]
    simp
  rw [e1, e2] at hget
  exact Option.some.inj hget

theorem sq_singularValues_eq_eigenvalues₀ {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    (Matrix.toEuclideanLin X).singularValues j.val ^ 2
      = (isHermitian_transpose_mul_self X).eigenvalues₀ ⟨j.val, by simp [j.isLt]⟩ := by
  classical
  set hX := isHermitian_transpose_mul_self X with hXdef
  set T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.adjoint (Matrix.toEuclideanLin X) ∘ₗ Matrix.toEuclideanLin X with hTdef
  have hsym : T.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self _
  have hsq := (Matrix.toEuclideanLin X).sq_singularValues_fin finrank_euclideanSpace_fin j
  have hlist1 := hsym.sort_roots_charpoly_eq_eigenvalues finrank_euclideanSpace_fin
  have hchar : T.charpoly = (Xᵀ * X).charpoly := by
    rw [hTdef, adjoint_comp_toEuclideanLin, ← charpoly_toEuclideanLin]
  rw [hchar] at hlist1
  have hlist2 := hX.sort_roots_charpoly_eq_eigenvalues₀
  rw [hlist2] at hlist1
  rw [hsq]
  exact ofFn_apply_of_eq (hsym.eigenvalues finrank_euclideanSpace_fin) hX.eigenvalues₀ hlist1.symm j
    (by simp [j.isLt])

theorem sv_eq_of_diag {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ} {S : Matrix (Fin n) (Fin m) ℝ}
    {V : Matrix (Fin m) (Fin m) ℝ} (hsvd : IsSVD X U S V) {i : Fin n} {j : Fin m}
    (hij : i.val = j.val) :
    S i j ^ 2 = (Matrix.toEuclideanLin X).singularValues j.val ^ 2 := by
  classical
  obtain ⟨hU, hV, hzero, hnonneg, hmono, hXeq⟩ := hsvd
  have hU' : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  have hV' : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hV
  have hUt : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hVt : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hV
  -- Sᵀ * S is diagonal with entries S k k ^2 summed over rows... actually (SᵀS) a b = ∑_k S k a * S k b
  -- Off-diagonal zero by hzero, diagonal = (S a a)^2 where a ranges Fin m (need a < n row exists? if j.val ≥ n then S entry... row i exists with i.val=j.val so fine)
  have hSSdiag : ∀ a b : Fin m, (Sᵀ * S) a b = if a = b then (∑ k : Fin n, S k a * S k b) else 0 := by
    intro a b
    by_cases hab : a = b
    · simp [hab, Matrix.mul_apply, Matrix.transpose_apply]
    · have : (Sᵀ * S) a b = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro k _
        -- S k a = 0 or S k b = 0 since k.val ≠ a.val or ≠ b.val (a≠b)
        by_cases hk : k.val = a.val
        · have hb : k.val ≠ b.val := by
            intro hkb; apply hab; exact Fin.ext (hk.symm.trans hkb)
          have : S k b = 0 := hzero k b hb
          simp [this, Matrix.transpose_apply]
        · have : S k a = 0 := hzero k a hk
          simp [this, Matrix.transpose_apply]
      simp [hab, this]
  -- conjugation: Vᵀ * (XᵀX) * V = SᵀS
  have hconj : Vᵀ * (Xᵀ * X) * V = Sᵀ * S := by
    have hXtX : Xᵀ * X = V * (Sᵀ * S) * Vᵀ := by
      rw [hXeq]
      have step1 : (U * S * Vᵀ)ᵀ * (U * S * Vᵀ) = V * (Sᵀ * (Uᵀ * U * S) * Vᵀ) := by
        simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [step1, hUt]
      simp [Matrix.mul_assoc]
    rw [hXtX]
    calc Vᵀ * (V * (Sᵀ * S) * Vᵀ) * V
        = (Vᵀ * V) * (Sᵀ * S) * (Vᵀ * V) := by simp [Matrix.mul_assoc]
      _ = Sᵀ * S := by rw [hVt]; simp
  -- charpoly (SᵀS) = charpoly (XᵀX) by unit conjugation
  have hchartS : (Sᵀ * S).charpoly = (Xᵀ * X).charpoly := by
    have hXtX : Xᵀ * X = V * (Sᵀ * S) * Vᵀ := by
      rw [hXeq]
      have step1 : (U * S * Vᵀ)ᵀ * (U * S * Vᵀ) = V * (Sᵀ * (Uᵀ * U * S) * Vᵀ) := by
        simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [step1, hUt]
      simp [Matrix.mul_assoc]
    rw [hXtX]
    let u : (Matrix (Fin m) (Fin m) ℝ)ˣ := ⟨V, Vᵀ, hV', hVt⟩
    have h1 := Matrix.charpoly_units_conj u (Sᵀ * S)
    have h2 : ((u : Matrix (Fin m) (Fin m) ℝ)⁻¹) = Vᵀ := by
      simp [u, Matrix.inv_eq_left_inv hVt]
    rw [h2] at h1
    exact h1.symm
  -- SᵀS is diagonal: (SᵀS) = diagonal d where d b = ∑ k, S k b ^2 ... but actually entry (b,b): ∑ k S k b * S k b; off diag S k b =0 for k.val≠b.val, and at most one k with k.val=b.val.
  -- d b = if ∃ k, k.val = b.val then (S k b)^2 else 0. For our j, i exists.
  set d : Fin m → ℝ := fun b => (Sᵀ * S) b b with hd
  have hdiag : Sᵀ * S = Matrix.diagonal d := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [hd, Matrix.diagonal_apply_eq]
    · have h0 : (Sᵀ * S) a b = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k.val = a.val
        · have hb : k.val ≠ b.val := fun hkb => hab (Fin.ext (hk.symm.trans hkb))
          simp [hzero k b hb, Matrix.transpose_apply]
        · simp [hzero k a hk, Matrix.transpose_apply]
      simp [h0, hab]
  -- eigenvalues₀ of diagonal d sorted = σ² sorted; d antitone? d b = (S i_b b)^2 if b.val < n else 0, and S diag antitone by hmono.
  -- Sorted list of d (as Fin m indexed) : need List.ofFn d sorted desc = List.ofFn σ².
  -- Use: both lists are sorts of roots of same charpoly. charpoly (diagonal d) roots = multiset of d values (with multiplicity, over ℝ: roots are d b's).
  -- σ² list = sort roots. d list is antitone (sorted desc) hence equals sort.
  have hdb : ∀ b : Fin m, d b = if h : b.val < n then S ⟨b.val, h⟩ b ^ 2 else 0 := by
    intro b
    rw [hd]
    by_cases hb : b.val < n
    · rw [dif_pos hb]
      show (Sᵀ * S) b b = S ⟨b.val, hb⟩ b ^ 2
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨b.val, hb⟩]
      · simp [Matrix.transpose_apply, sq]
      · intro k _ hk
        have hkb : k.val ≠ b.val := fun h => hk (Fin.ext h)
        simp [hzero k b hkb, Matrix.transpose_apply]
      · simp
    · rw [dif_neg hb]
      show (Sᵀ * S) b b = 0
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      have hk : k.val ≠ b.val := by
        intro h; apply hb; rw [← h]; exact k.isLt
      simp [hzero k b hk, Matrix.transpose_apply]
  have hdanti : Antitone d := by
    intro a b hab
    rw [hdb a, hdb b]
    by_cases hb : b.val < n
    · rw [dif_pos hb]
      by_cases ha : a.val < n
      · rw [dif_pos ha]
        have hle : S ⟨b.val, hb⟩ b ≤ S ⟨a.val, ha⟩ a := hmono ⟨a.val, ha⟩ a ⟨b.val, hb⟩ b rfl rfl hab
        have hnn1 : 0 ≤ S ⟨b.val, hb⟩ b := hnonneg _ _ rfl
        have hnn2 : 0 ≤ S ⟨a.val, ha⟩ a := hnonneg _ _ rfl
        exact pow_le_pow_left₀ hnn1 hle 2
      · rw [dif_neg ha]; exfalso; omega
    · rw [dif_neg hb]
      by_cases ha : a.val < n
      · rw [dif_pos ha]; positivity
      · rw [dif_neg ha]
  -- sorted roots list for XᵀX equals ofFn σ² = ofFn (eigenvalues₀) and also sort of roots of diagonal d = ofFn d (antitone => sorted)
  have hσlist : List.ofFn (fun j : Fin m => (Matrix.toEuclideanLin X).singularValues j.val ^ 2)
      = ((Xᵀ * X).charpoly.roots.map RCLike.re).sort (· ≥ ·) := by
    have h := (isHermitian_transpose_mul_self X).sort_roots_charpoly_eq_eigenvalues₀
    rw [h]
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_ofFn]
      have hklt : k < m := by simpa using hk1
      exact sq_singularValues_eq_eigenvalues₀ X ⟨k, hklt⟩
  have hdlist : List.ofFn d = ((Xᵀ * X).charpoly.roots.map RCLike.re).sort (· ≥ ·) := by
    have hroots : (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map (fun b => (d b : ℝ)) := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp [Polynomial.roots_X_sub_C]
      · apply Finset.prod_ne_zero_iff.mpr
        intro i _
        exact Polynomial.X_sub_C_ne_zero _
    have hmap : (Finset.univ.val.map (fun b => (d b : ℝ))).map RCLike.re = Finset.univ.val.map d := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro b _
      simp
    have hdiaglist : List.ofFn d = ((Matrix.diagonal d).charpoly.roots.map RCLike.re).sort (· ≥ ·) := by
      rw [hroots, hmap]
      have hmult : (Finset.univ.val.map d : Multiset ℝ) = ↑(List.ofFn d) := by simp [List.ofFn]
      rw [hmult, Multiset.coe_sort]
      apply (List.mergeSort_eq_self (· ≥ ·) ?_).symm
      rw [← List.sortedGE_iff_pairwise]
      have hanti : Antitone (List.ofFn d).get := by
        intro a b hab
        simp only [List.get_ofFn]
        exact hdanti hab
      exact hanti.sortedGE
    have hcharEq : (Matrix.diagonal d).charpoly = (Xᵀ * X).charpoly := by
      rw [← hdiag]; exact hchartS
    rw [hcharEq] at hdiaglist
    exact hdiaglist
  -- conclude S i j ^2 = d j = σ_j^2
  have hdij : d j = S i j ^ 2 := by
    rw [hdb j]
    have hn : j.val < n := by rw [← hij]; exact i.isLt
    rw [dif_pos hn]
    congr 2
    exact Fin.ext hij.symm
  rw [← hdij]
  have hlistEq : List.ofFn d = List.ofFn (fun j : Fin m => (Matrix.toEuclideanLin X).singularValues j.val ^ 2) := by
    rw [hdlist, hσlist]
  exact congrFun (List.ofFn_inj.mp hlistEq) j


end ProjLikeRetr.FixedRank


theorem frobSq_entries {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem norm_eq_of_sq_eq {a b : ℕ} {M N : Matrix (Fin a) (Fin b) ℝ}
    (h : ‖M‖ ^ 2 = ‖N‖ ^ 2) : ‖M‖ = ‖N‖ := by
  have habs : |‖M‖| = |‖N‖| := by
    rw [← sq_eq_sq_iff_abs_eq_abs]
    exact h
  rwa [abs_of_nonneg (norm_nonneg M), abs_of_nonneg (norm_nonneg N)] at habs

theorem norm_orth_mul_left {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖U * A‖ = ‖A‖ := by
  classical
  have hUt : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hcol : ∀ k l : Fin n, ∑ i, U i k * U i l = if k = l then 1 else 0 := by
    intro k l
    have h := congrFun (congrFun hUt k) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [h]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Matrix.one_apply_ne hkl]
  apply norm_eq_of_sq_eq
  rw [frobSq_entries, frobSq_entries]
  have step : ∀ j : Fin m, ∑ i : Fin n, (U * A) i j ^ 2 = ∑ k : Fin n, (A k j) ^ 2 := by
    intro j
    calc ∑ i : Fin n, (U * A) i j ^ 2
        = ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, (U i k * U i l) * (A k j * A l j) := by
          apply Finset.sum_congr rfl; intro i _
          rw [Matrix.mul_apply, sq, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro l _
          ring
      _ = ∑ k : Fin n, ∑ l : Fin n, (∑ i : Fin n, U i k * U i l) * (A k j * A l j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l _
          rw [Finset.sum_mul]
      _ = ∑ k : Fin n, (A k j) ^ 2 := by
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_eq_single k]
          · rw [hcol k k, if_pos rfl, one_mul, sq]
          · intro l _ hlk
            rw [hcol k l, if_neg (Ne.symm hlk), zero_mul]
          · intro h; simp at h
  calc (∑ i, ∑ j, (U * A) i j ^ 2) = ∑ j, ∑ i, (U * A) i j ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ k, (A k j) ^ 2 := Finset.sum_congr rfl fun j _ => step j
    _ = ∑ i, ∑ j, A i j ^ 2 := Finset.sum_comm

theorem norm_mul_orthT_right {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ‖A * Vᵀ‖ = ‖A‖ := by
  classical
  have hV' : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hV
  have hrow : ∀ i j k : Fin n, True := fun _ _ _ => trivial
  have hrowsum : ∀ k l : Fin m, ∑ j, V j k * V j l = if k = l then 1 else 0 := by
    intro k l
    have hVt : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hV
    have h := congrFun (congrFun hVt k) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [h]; by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Matrix.one_apply_ne hkl]
  apply norm_eq_of_sq_eq
  rw [frobSq_entries, frobSq_entries]
  have step : ∀ i : Fin n, ∑ j : Fin m, (A * Vᵀ) i j ^ 2 = ∑ k : Fin m, (A i k) ^ 2 := by
    intro i
    calc ∑ j : Fin m, (A * Vᵀ) i j ^ 2
        = ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (A i k * A i l) * (V j k * V j l) := by
          apply Finset.sum_congr rfl; intro j _
          have e : (A * Vᵀ) i j = ∑ k : Fin m, A i k * V j k := by
            rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro k _; simp [Matrix.transpose_apply]
          rw [e, sq, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro l _
          ring
      _ = ∑ k : Fin m, ∑ l : Fin m, (A i k * A i l) * (∑ j : Fin m, V j k * V j l) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l _
          rw [Finset.mul_sum]
      _ = ∑ k : Fin m, (A i k) ^ 2 := by
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_eq_single k]
          · rw [hrowsum k k, if_pos rfl, mul_one, sq]
          · intro l _ hlk
            rw [hrowsum k l, if_neg (Ne.symm hlk), mul_zero]
          · intro h; simp at h
  exact Finset.sum_congr rfl fun i _ => step i


open scoped Matrix Matrix.Norms.Frobenius
open Matrix Filter Finset

namespace ProjLikeRetr.FixedRank

theorem diagEntry_nonneg_of_svd {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ} {S : Matrix (Fin n) (Fin m) ℝ}
    {V : Matrix (Fin m) (Fin m) ℝ} (hsvd : IsSVD X U S V) {j : Fin m}
    (h : j.val < n) :
    S ⟨j.val, h⟩ j = (Matrix.toEuclideanLin X).singularValues j.val := by
  classical
  obtain ⟨hU, hV, hzero, hnonneg, hmono, hXeq⟩ := hsvd
  have hsq := sv_eq_of_diag ⟨hU, hV, hzero, hnonneg, hmono, hXeq⟩ (show (⟨j.val, h⟩ : Fin n).val = j.val from rfl)
  have h1 : S ⟨j.val, h⟩ j = Real.sqrt (S ⟨j.val, h⟩ j ^ 2) := by
    rw [Real.sqrt_sq (hnonneg _ _ rfl)]
  have h2 : (Matrix.toEuclideanLin X).singularValues j.val
      = Real.sqrt ((Matrix.toEuclideanLin X).singularValues j.val ^ 2) :=
    (Real.sqrt_sq ((Matrix.toEuclideanLin X).singularValues_nonneg _)).symm
  rw [h1, h2, hsq]

theorem sv_eq_of_isSVD {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ} {S : Matrix (Fin n) (Fin m) ℝ}
    {V : Matrix (Fin m) (Fin m) ℝ} (hsvd : IsSVD X U S V) (j : Fin m) (h : j.val < n) :
    S ⟨j.val, h⟩ j = (Matrix.toEuclideanLin X).singularValues j.val :=
  diagEntry_nonneg_of_svd hsvd h

theorem rank_truncSVD_platform_le {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin m) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (r : ℕ) :
    (truncSVD r U S V).rank ≤ r := by
  classical
  unfold truncSVD
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  refine (Matrix.rank_mul_le_right _ _).trans ?_
  set M : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of (fun i j => if i.val = j.val ∧ i.val < r then S i j else 0) with hMdef
  -- rank ≤ #{nonzero columns} via transpose + row support lemma
  have hrankT : Mᵀ.rank ≤ (Finset.univ.filter (fun j : Fin m => j.val < r)).card := by
    apply Matrix.rank_le_card_of_support_subset
    intro j hj
    simp only [Function.support, Set.mem_setOf_eq, ne_eq, sub_eq_zero] at hj
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hjr
    apply hj
    funext i
    show M i j = 0
    simp only [hMdef, Matrix.of_apply]
    rw [if_neg]
    rintro ⟨hEq, hlt⟩
    exact hjr (hEq ▸ hlt)
  have hcard : (Finset.univ.filter (fun j : Fin m => j.val < r)).card ≤ r := by
    calc (Finset.univ.filter (fun j : Fin m => j.val < r)).card
        ≤ (Finset.range r).card := by
          apply Finset.card_le_card_of_injOn Fin.val
          · intro j hj
            have hj2 : j.val < r := (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr hj2
          · intro a _ b _ hab
            exact Fin.ext hab
      _ = r := Finset.card_range r
  have hrankEq : M.rank = Mᵀ.rank := (Matrix.rank_transpose M).symm
  omega

theorem frobenius_sq_orth_mul {n m : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [norm_orth_mul_left U hU A]

theorem frobenius_sq_mul_orthT {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {V : Matrix (Fin m) (Fin m) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ‖A * Vᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [norm_mul_orthT_right A V hV]


theorem finrank_range_toEuclideanLin {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    Module.finrank ℝ (Matrix.toEuclideanLin A).range = A.rank := by
  have hlin : Matrix.toEuclideanLin A
      = Matrix.toLin (EuclideanSpace.basisFun (Fin b) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin a) ℝ).toBasis A := by
    ext v i
    simp [Matrix.toEuclideanLin_apply, Matrix.toLin_apply, PiLp.basisFun_repr, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hrange : (Matrix.toEuclideanLin A).range
      = (Matrix.toLin (EuclideanSpace.basisFun (Fin b) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin a) ℝ).toBasis A).range := by rw [hlin]
  rw [hrange]
  exact (A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin a) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin b) ℝ).toBasis).symm

set_option maxHeartbeats 8000000 in
theorem rank_truncSVD_platform_eq {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ} {S : Matrix (Fin n) (Fin m) ℝ}
    {V : Matrix (Fin m) (Fin m) ℝ} (hsvd : IsSVD X U S V) {r : ℕ} (hr : 0 < r)
    (hpos : 0 < (Matrix.toEuclideanLin X).singularValues (r - 1)) :
    (truncSVD r U S V).rank = r := by
  classical
  have hle : (truncSVD r U S V).rank ≤ r := rank_truncSVD_platform_le U S V r
  -- r ≤ n and r ≤ m from σ_{r-1}(X) > 0
  have hr_le_n : r ≤ n := by
    by_contra hcon
    have hcon2 : n < r := Nat.lt_of_not_ge hcon
    have hz : (Matrix.toEuclideanLin X).singularValues (r - 1) = 0 := by
      have hfin : Module.finrank ℝ (Matrix.toEuclideanLin X).range ≤ r - 1 := by
        rw [finrank_range_toEuclideanLin]
        have h1 : X.rank ≤ n := Matrix.rank_le_height X
        omega
      exact (LinearMap.singularValues_eq_zero_iff_le_finrank_range (T := Matrix.toEuclideanLin X)).mpr hfin
    linarith
  have hr_le_m : r ≤ m := by
    by_contra hcon
    have hcon2 : m < r := Nat.lt_of_not_ge hcon
    have hz : (Matrix.toEuclideanLin X).singularValues (r - 1) = 0 := by
      have hfin : Module.finrank ℝ (Matrix.toEuclideanLin X).range ≤ r - 1 := by
        rw [finrank_range_toEuclideanLin]
        have h1 : X.rank ≤ m := by simpa using Matrix.rank_le_card_width X
        omega
      exact (LinearMap.singularValues_eq_zero_iff_le_finrank_range (T := Matrix.toEuclideanLin X)).mpr hfin
    linarith
  -- σ_{r-1}(trunc) = σ_{r-1}(X) > 0 via Atlas trunc_action on rightSingularBasis:
  -- trunc_platform = Atlas trunc (proved by uniqueness trick below needs rank=r... circular?)
  -- Instead: finrank range trunc ≥ r via independent family trunc(w j), j.val<r.
  obtain ⟨hU, hV, hzeroS, hnonneg, hmono, hXeq⟩ := hsvd
  have hV' : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hV
  set S' : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of (fun i j => if i.val = j.val ∧ i.val < r then S i j else 0) with hS'def
  have hP : truncSVD r U S V = U * S' * Vᵀ := rfl
  set w : Fin m → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 (fun k => V k j) with hwdef
  have hw_apply : ∀ j k, (w j).ofLp k = V k j := fun j k => rfl
  have hVV : ∀ j : Fin m, Matrix.toEuclideanLin (Vᵀ) (w j)
      = EuclideanSpace.basisFun (Fin m) ℝ j := by
    intro j
    ext k
    show (Matrix.mulVec Vᵀ (w j).ofLp) k = _
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
    rw [Matrix.mulVec, dotProduct]
    have hVt2 : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hV
    have h := congrFun (congrFun hVt2 k) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    have hsum : ∑ i, Vᵀ k i * (w j).ofLp i = if k = j then (1:ℝ) else 0 := by
      have h2 : (∑ i, Vᵀ k i * (w j).ofLp i) = ∑ i, Vᵀ k i * V i j := by
        apply Finset.sum_congr rfl
        intro l _
        rw [hw_apply]
      rw [h2, ← h]
    rw [hsum]
  have hS'ej : ∀ (j : Fin m) (hjr : j.val < r) (hjn : j.val < n),
      Matrix.toEuclideanLin S' (EuclideanSpace.basisFun (Fin m) ℝ j)
        = S ⟨j.val, hjn⟩ j • (EuclideanSpace.basisFun (Fin n) ℝ ⟨j.val, hjn⟩) := by
    intro j hjr hjn
    ext i
    have hbj : (EuclideanSpace.basisFun (Fin m) ℝ j).ofLp = (fun k => if k = j then (1:ℝ) else 0) := by
      funext k
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
    show ((Matrix.toEuclideanLin S') (EuclideanSpace.basisFun (Fin m) ℝ j)).ofLp i = _
    rw [Matrix.toEuclideanLin_apply]
    show (S' *ᵥ (EuclideanSpace.basisFun (Fin m) ℝ j).ofLp) i = _
    rw [hbj, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · have hS'ij : S' i j = if i.val = j.val ∧ i.val < r then S i j else 0 := rfl
      rw [hS'ij]
      simp only [EuclideanSpace.basisFun_apply, Equiv.coe_fn_mk, Pi.single_apply]
      by_cases hi : i.val = j.val
      · have hlt : i.val < r := by rw [hi]; exact hjr
        have hieq : i = (⟨j.val, hjn⟩ : Fin n) := Fin.ext hi
        rw [if_pos ⟨hi, hlt⟩]
        simp [hieq]
      · have hne : i ≠ (⟨j.val, hjn⟩ : Fin n) := by
          intro hEq
          apply hi
          rw [hEq]
        rw [if_neg (fun h => hi h.1)]
        simp [hne, hzeroS i j hi]
    · intro k _ hkj
      have hne : k ≠ j := fun h => hkj h
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hσpos : ∀ j : Fin m, j.val < r → 0 < (Matrix.toEuclideanLin X).singularValues j.val := by
    intro j hj
    have hle2 : j.val ≤ r - 1 := by omega
    have hanti := (Matrix.toEuclideanLin X).singularValues_antitone hle2
    linarith
  have htruncw : ∀ (j : Fin m) (hjr : j.val < r) (hjn : j.val < n),
      Matrix.toEuclideanLin (truncSVD r U S V) (w j)
        = (Matrix.toEuclideanLin X).singularValues j.val •
          Matrix.toEuclideanLin U (EuclideanSpace.basisFun (Fin n) ℝ
            ⟨j.val, hjn⟩) := by
    intro j hjr hjn
    have h1 : Matrix.toEuclideanLin (truncSVD r U S V) (w j)
        = Matrix.toEuclideanLin U (Matrix.toEuclideanLin S'
            (EuclideanSpace.basisFun (Fin m) ℝ j)) := by
      rw [hP]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      rw [hVV j]
    rw [h1, hS'ej j hjr hjn,
      diagEntry_nonneg_of_svd ⟨hU, hV, hzeroS, hnonneg, hmono, hXeq⟩ hjn]
    rw [map_smul]
  -- U injective (orthogonal)
  have hUinj : Function.Injective (Matrix.toEuclideanLin U) := by
    have hUt : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
    intro a b hab
    have h2 : (Matrix.toEuclideanLin (Uᵀ) ∘ₗ Matrix.toEuclideanLin U) a
        = (Matrix.toEuclideanLin (Uᵀ) ∘ₗ Matrix.toEuclideanLin U) b := by
      simp only [LinearMap.comp_apply]
      rw [hab]
    have h3 : (Matrix.toEuclideanLin (Uᵀ) ∘ₗ Matrix.toEuclideanLin U) = LinearMap.id := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [show ((Matrix.toLpLin 2 2) Uᵀ) ∘ₗ ((Matrix.toLpLin 2 2) U)
          = (Matrix.toLpLin 2 2) (Uᵀ * U) from (Matrix.toLpLin_mul_same 2 Uᵀ U).symm, hUt]
      ext v i
      simp [Matrix.toLpLin_apply]
    rw [h3] at h2
    exact h2
  -- independent family indexed by {j // j.val < r}
  have hli : LinearIndependent ℝ
      (fun j : {j : Fin m // j.val < r} =>
        Matrix.toEuclideanLin (truncSVD r U S V) (w j.1)) := by
    have hbasis_li : LinearIndependent ℝ
        (fun j : {j : Fin m // j.val < r} =>
          EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1.val, by have h1 := j.2; omega⟩) := by
      have hinj : Function.Injective
          (fun j : {j : Fin m // j.val < r} => (⟨j.1.val, by have h1 := j.2; omega⟩ : Fin n)) := by
        intro a b hab
        apply Subtype.ext
        apply Fin.ext
        have h2 := congrArg Fin.val hab
        exact h2
      exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.comp _ hinj
    have hker : LinearMap.ker (Matrix.toEuclideanLin U) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact hUinj
    have hUli : LinearIndependent ℝ
        (fun j : {j : Fin m // j.val < r} => Matrix.toEuclideanLin U
          (EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1.val, by have h1 := j.2; omega⟩)) :=
      hbasis_li.map' _ hker
    -- scale by σ_j ≠ 0
    have hscaled : ∀ j : {j : Fin m // j.val < r},
        Matrix.toEuclideanLin (truncSVD r U S V) (w j.1) =
          (Matrix.toEuclideanLin X).singularValues j.1.val •
            (fun j : {j : Fin m // j.val < r} => Matrix.toEuclideanLin U
              (EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1.val, by have h1 := j.2; omega⟩)) j := by
      intro j
      have hjn : j.1.val < n := by have h1 := j.2; omega
      have := htruncw j.1 j.2 hjn
      exact this
    rw [show (fun j : {j : Fin m // j.val < r} =>
        Matrix.toEuclideanLin (truncSVD r U S V) (w j.1)) =
      (fun j : {j : Fin m // j.val < r} => (Matrix.toEuclideanLin X).singularValues j.1.val •
        (fun j : {j : Fin m // j.val < r} => Matrix.toEuclideanLin U
          (EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1.val, by have h1 := j.2; omega⟩)) j) from funext hscaled]
    have hunits : ∀ j : {j : Fin m // j.val < r},
        (Units.mk0 ((Matrix.toEuclideanLin X).singularValues j.1.val) (ne_of_gt (hσpos j.1 j.2))) •
          (fun j : {j : Fin m // j.val < r} => Matrix.toEuclideanLin U
            (EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1.val, by have h1 := j.2; omega⟩)) j =
        (Matrix.toEuclideanLin X).singularValues j.1.val •
          (fun j : {j : Fin m // j.val < r} => Matrix.toEuclideanLin U
            (EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1.val, by have h1 := j.2; omega⟩)) j := by
      intro j
      simp only [Units.smul_def, Units.val_mk0, smul_eq_mul]
    rw [show (fun j : {j : Fin m // j.val < r} => (Matrix.toEuclideanLin X).singularValues j.1.val •
        (fun j : {j : Fin m // j.val < r} => Matrix.toEuclideanLin U
          (EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1.val, by have h1 := j.2; omega⟩)) j) =
      (fun j => (Units.mk0 ((Matrix.toEuclideanLin X).singularValues j.1.val) (ne_of_gt (hσpos j.1 j.2))) •
        (fun j : {j : Fin m // j.val < r} => Matrix.toEuclideanLin U
          (EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1.val, by have h1 := j.2; omega⟩)) j) from
        funext fun j => (hunits j).symm]
    exact hUli.units_smul _
  -- finrank range ≥ card ι = r
  have hιcard : Fintype.card {j : Fin m // j.val < r} = r := by
    have hequiv : {j : Fin m // j.val < r} ≃ Fin r := by
      refine ⟨fun j => ⟨j.1.val, j.2⟩, fun k => ⟨⟨k.val, by have h1 := k.isLt; omega⟩, k.isLt⟩, ?_, ?_⟩
      · intro j
        apply Subtype.ext
        apply Fin.ext
        rfl
      · intro k
        apply Fin.ext
        rfl
    rw [Fintype.card_congr hequiv, Fintype.card_fin]
  have hge : r ≤ (truncSVD r U S V).rank := by
    rw [← finrank_range_toEuclideanLin]
    have hsub : LinearIndependent ℝ
        (fun j : {j : Fin m // j.val < r} =>
          (⟨Matrix.toEuclideanLin (truncSVD r U S V) (w j.1), ⟨w j.1, rfl⟩⟩ :
            (Matrix.toEuclideanLin (truncSVD r U S V)).range)) :=
      hli.of_comp (Matrix.toEuclideanLin (truncSVD r U S V)).range.subtype
    have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : {j : Fin m // j.val < r} =>
          (⟨Matrix.toEuclideanLin (truncSVD r U S V) (w j.1), ⟨w j.1, rfl⟩⟩ :
            (Matrix.toEuclideanLin (truncSVD r U S V)).range))) =
        Fintype.card {j : Fin m // j.val < r} := finrank_span_eq_card hsub
    have hcard : Fintype.card {j : Fin m // j.val < r} ≤
        Module.finrank ℝ (Matrix.toEuclideanLin (truncSVD r U S V)).range := by
      rw [← hspan]
      have hle : Submodule.span ℝ (Set.range fun j : {j : Fin m // j.val < r} =>
            (⟨Matrix.toEuclideanLin (truncSVD r U S V) (w j.1), ⟨w j.1, rfl⟩⟩ :
              (Matrix.toEuclideanLin (truncSVD r U S V)).range)) ≤ ⊤ := le_top
      have hmono := Submodule.finrank_mono (R := ℝ) hle
      rwa [finrank_top] at hmono
    rw [hιcard] at hcard
    exact hcard
  omega

end ProjLikeRetr.FixedRank

open scoped Matrix Matrix.Norms.Frobenius
open Matrix Finset


namespace ProjLikeRetr.FixedRank

open RandomGradFree.Nonsmooth


theorem norm_sq_mul_orthT_right_aux {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {V : Matrix (Fin m) (Fin m) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ‖A * Vᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [norm_mul_orthT_right A V hV]

theorem frobenius_sq_orth_mul_aux {n m : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [norm_orth_mul_left U hU A]

set_option maxHeartbeats 1600000 in
theorem projection_fixed_rank {n m : ℕ} (r : ℕ) (hr : 0 < r) (Xbar X : Matrix (Fin n) (Fin m) ℝ)
    (hXbar : Xbar ∈ rankSet r) (hX : ‖X - Xbar‖ < sv Xbar r / 2)
    (U : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (hsvd : IsSVD X U S V) :
    {Y | IsMetricProjection (rankSet r) X Y} = {truncSVD r U S V} := by
  classical
  obtain ⟨hU, hV, hzeroS, hnonnegS, hmonoS, hXeq⟩ := hsvd
  -- Singular values of X, 0-based shorthand
  set σ : ℕ → ℝ := fun j => (Matrix.toEuclideanLin X).singularValues j with hσdef
  -- Gap from gap_3_8_proved: σ_{r} < sv X r / ... precisely σ_r(X) < σ_{r-1}(X)
  obtain ⟨hg1, hg2⟩ := gap_3_8_proved r hr Xbar X hXbar hX
  have hσr : sv X (r + 1) = σ r := by
    have e : r + 1 - 1 = r := by omega
    unfold sv; rw [e]
  have hσrm1 : sv X r = σ (r - 1) := rfl
  have hσpos : 0 < σ (r - 1) := by
    have hnn : 0 ≤ sv Xbar r := by
      unfold sv; exact LinearMap.singularValues_nonneg _ _
    rw [hσrm1] at hg2
    linarith
  have hgapAtlas : ∀ i < r, σ r < σ i := by
    intro i hi
    have hlt : σ r < σ (r - 1) := by rw [← hσr, ← hσrm1]; linarith [hg1, hg2]
    have hle : σ (r - 1) ≤ σ i :=
      (Matrix.toEuclideanLin X).singularValues_antitone (by omega)
    exact hlt.trans_le hle
  -- Platform truncation has rank exactly r
  have hrankPlat : (truncSVD r U S V).rank = r :=
    rank_truncSVD_platform_eq ⟨hU, hV, hzeroS, hnonnegS, hmonoS, hXeq⟩ hr hσpos
  -- Error formula for the platform truncation
  set M : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of (fun i j => if i.val = j.val ∧ i.val < r then S i j else 0) with hMdef
  have herr : ‖X - truncSVD r U S V‖ ^ 2 = ∑ j ∈ Finset.Ico r m, σ j ^ 2 := by
    have hsub : X - truncSVD r U S V = U * (S - M) * Vᵀ := by
      have e : truncSVD r U S V = U * M * Vᵀ := rfl
      rw [hXeq, e, Matrix.mul_sub, Matrix.sub_mul]
    have hnorm : ‖X - truncSVD r U S V‖ ^ 2 = ‖S - M‖ ^ 2 := by
      rw [hsub, norm_sq_mul_orthT_right_aux _ hV, frobenius_sq_orth_mul_aux hU]
    rw [hnorm, frobSq_entries]
    have hcol : ∀ j : Fin m, (∑ i : Fin n, (S - M) i j ^ 2) =
        if r ≤ j.val then σ j.val ^ 2 else 0 := by
      intro j
      by_cases hjr : r ≤ j.val
      · rw [if_pos hjr]
        by_cases hjn : j.val < n
        · have hentry : ∀ i : Fin n, (S - M) i j ^ 2 =
              if i.val = j.val then (S i j) ^ 2 else 0 := by
            intro i
            by_cases hij : i.val = j.val
            · rw [Matrix.sub_apply]
              have hMi : M i j = 0 := by
                simp only [hMdef, Matrix.of_apply]
                rw [if_neg (fun h => by have := h.2; omega)]
              simp only [hMi, sub_zero, if_pos hij]
            · rw [Matrix.sub_apply]
              have hMi : M i j = 0 := by
                simp only [hMdef, Matrix.of_apply]
                rw [if_neg (fun h => hij h.1)]
              have hSi : S i j = 0 := hzeroS i j hij
              rw [hMi, hSi, sub_zero, if_neg hij]
              simp
          rw [Finset.sum_congr rfl (fun i _ => hentry i)]
          rw [Finset.sum_eq_single ⟨j.val, hjn⟩]
          · rw [if_pos rfl]
            exact (sv_eq_of_diag ⟨hU, hV, hzeroS, hnonnegS, hmonoS, hXeq⟩ rfl).trans (by rw [hσdef])
          · intro i _ hi
            rw [if_neg]
            intro hEq
            apply hi
            exact Fin.ext hEq
          · intro h; exact absurd (Finset.mem_univ _) h
        · -- j.val ≥ n: every term vanishes and σ j.val = 0
          have hσ0 : σ j.val = 0 := by
            have hfin : Module.finrank ℝ (Matrix.toEuclideanLin X).range ≤ j.val := by
              rw [finrank_range_toEuclideanLin]
              have h1 : X.rank ≤ n := by simpa using Matrix.rank_le_height X
              have h2 : n ≤ j.val := Nat.le_of_not_gt hjn
              omega
            have := (LinearMap.singularValues_eq_zero_iff_le_finrank_range
              (T := Matrix.toEuclideanLin X)).mpr hfin
            exact this
          rw [hσ0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          apply Finset.sum_eq_zero
          intro i _
          have hij : i.val ≠ j.val := fun h => hjn (h ▸ i.isLt)
          have hMi : M i j = 0 := by
            simp only [hMdef, Matrix.of_apply]
            rw [if_neg (fun h => hij h.1)]
          rw [Matrix.sub_apply, hMi, hzeroS i j hij, sub_zero]
          simp
      · rw [if_neg hjr]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hij : i.val = j.val
        · have hMi : M i j = S i j := by
            simp only [hMdef, Matrix.of_apply]
            rw [if_pos ⟨hij, by rw [hij]; omega⟩]
          rw [Matrix.sub_apply, hMi, sub_self]
          simp
        · have hMi : M i j = 0 := by
            simp only [hMdef, Matrix.of_apply]
            rw [if_neg (fun h => hij h.1)]
          rw [Matrix.sub_apply, hMi, hzeroS i j hij, sub_zero]
          simp
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun j _ => hcol j), ← Finset.sum_filter]
    apply Finset.sum_bij (fun i _ => i.val)
    · intro i hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
    · intro i _ j _ h
      exact Fin.ext h
    · intro j hj
      refine ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, ?_, rfl⟩
      simp [(Finset.mem_Ico.mp hj).1]
    · intro i hi
      rfl
  -- Platform truncation = Atlas truncation, by Eckart–Young uniqueness
  have hplat : truncSVD r U S V = Matrix.EckartYoungFrobenius.truncSVD X r :=
    Matrix.EckartYoungFrobenius.eq_truncSVD_of_frobenius_sub_sq_le X hgapAtlas
      (rank_truncSVD_platform_le U S V r) (le_of_eq herr)
  -- Main equality of sets
  ext Y
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro hY
    obtain ⟨hYmem, hYmin⟩ := hY
    have hYle : Y.rank ≤ r := le_of_eq hYmem
    have hYdist : ‖X - Y‖ ≤ ‖X - truncSVD r U S V‖ :=
      hYmin _ hrankPlat
    have hYsq : ‖X - Y‖ ^ 2 ≤ ∑ j ∈ Finset.Ico r m, σ j ^ 2 := by
      rw [← herr]
      exact pow_le_pow_left₀ (norm_nonneg _) hYdist 2
    have := Matrix.EckartYoungFrobenius.eq_truncSVD_of_frobenius_sub_sq_le X hgapAtlas hYle hYsq
    rw [← hplat] at this
    exact this
  · intro hYeq
    subst hYeq
    refine ⟨hrankPlat, fun w hw => ?_⟩
    have hlow : ∑ j ∈ Finset.Ico r m, σ j ^ 2 ≤ ‖X - w‖ ^ 2 :=
      Matrix.EckartYoungFrobenius.sum_sq_singularValues_le_frobenius_sub_sq X w (le_of_eq hw)
    have hsq : ‖X - truncSVD r U S V‖ ^ 2 ≤ ‖X - w‖ ^ 2 := by rw [herr]; exact hlow
    exact le_of_sq_le_sq hsq (norm_nonneg _)

set_option maxHeartbeats 1600000 in
theorem eckart_young_unique {n m : ℕ} (r : ℕ) (hr : 0 < r) (X : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (hsvd : IsSVD X U S V) (hgap : sv X (r + 1) < sv X r) :
    {Y | IsMetricProjection (rankLeSet r) X Y} = {truncSVD r U S V} := by
  classical
  obtain ⟨hU, hV, hzeroS, hnonnegS, hmonoS, hXeq⟩ := hsvd
  set σ : ℕ → ℝ := fun j => (Matrix.toEuclideanLin X).singularValues j with hσdef
  have hσr : sv X (r + 1) = σ r := by
    have e : r + 1 - 1 = r := by omega
    unfold sv; rw [e]
  have hσrm1 : sv X r = σ (r - 1) := rfl
  have hgapStep : σ r < σ (r - 1) := by rw [← hσr, ← hσrm1]; exact hgap
  have hgapAtlas : ∀ i < r, σ r < σ i := by
    intro i hi
    have hle : σ (r - 1) ≤ σ i := (Matrix.toEuclideanLin X).singularValues_antitone (by omega)
    exact hgapStep.trans_le hle
  have hrankPlat : (truncSVD r U S V).rank ≤ r := rank_truncSVD_platform_le U S V r
  set M : Matrix (Fin n) (Fin m) ℝ := Matrix.of (fun i j => if i.val = j.val ∧ i.val < r then S i j else 0) with hMdef
  have herr : ‖X - truncSVD r U S V‖ ^ 2 = ∑ j ∈ Finset.Ico r m, σ j ^ 2 := by
    have hsub : X - truncSVD r U S V = U * (S - M) * Vᵀ := by
      have e : truncSVD r U S V = U * M * Vᵀ := rfl
      rw [hXeq, e, Matrix.mul_sub, Matrix.sub_mul]
    have hnorm : ‖X - truncSVD r U S V‖ ^ 2 = ‖S - M‖ ^ 2 := by
      rw [hsub, norm_sq_mul_orthT_right_aux _ hV, frobenius_sq_orth_mul_aux hU]
    rw [hnorm, frobSq_entries]
    have hcol : ∀ j : Fin m, (∑ i : Fin n, (S - M) i j ^ 2) =
        if r ≤ j.val then σ j.val ^ 2 else 0 := by
      intro j
      by_cases hjr : r ≤ j.val
      · rw [if_pos hjr]
        by_cases hjn : j.val < n
        · have hentry : ∀ i : Fin n, (S - M) i j ^ 2 =
              if i.val = j.val then (S i j) ^ 2 else 0 := by
            intro i
            by_cases hij : i.val = j.val
            · rw [Matrix.sub_apply]
              have hMi : M i j = 0 := by
                simp only [hMdef, Matrix.of_apply]
                rw [if_neg (fun h => by have := h.2; omega)]
              simp only [hMi, sub_zero, if_pos hij]
            · rw [Matrix.sub_apply]
              have hMi : M i j = 0 := by
                simp only [hMdef, Matrix.of_apply]
                rw [if_neg (fun h => hij h.1)]
              have hSi : S i j = 0 := hzeroS i j hij
              rw [hMi, hSi, sub_zero, if_neg hij]
              simp
          rw [Finset.sum_congr rfl (fun i _ => hentry i)]
          rw [Finset.sum_eq_single ⟨j.val, hjn⟩]
          · rw [if_pos rfl]
            exact (sv_eq_of_diag ⟨hU, hV, hzeroS, hnonnegS, hmonoS, hXeq⟩ rfl).trans (by rw [hσdef])
          · intro i _ hi
            rw [if_neg]
            intro hEq
            apply hi
            exact Fin.ext hEq
          · intro h; exact absurd (Finset.mem_univ _) h
        · -- j.val ≥ n: every term vanishes and σ j.val = 0
          have hσ0 : σ j.val = 0 := by
            have hfin : Module.finrank ℝ (Matrix.toEuclideanLin X).range ≤ j.val := by
              rw [finrank_range_toEuclideanLin]
              have h1 : X.rank ≤ n := by simpa using Matrix.rank_le_height X
              have h2 : n ≤ j.val := Nat.le_of_not_gt hjn
              omega
            have := (LinearMap.singularValues_eq_zero_iff_le_finrank_range
              (T := Matrix.toEuclideanLin X)).mpr hfin
            exact this
          rw [hσ0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          apply Finset.sum_eq_zero
          intro i _
          have hij : i.val ≠ j.val := fun h => hjn (h ▸ i.isLt)
          have hMi : M i j = 0 := by
            simp only [hMdef, Matrix.of_apply]
            rw [if_neg (fun h => hij h.1)]
          rw [Matrix.sub_apply, hMi, hzeroS i j hij, sub_zero]
          simp
      · rw [if_neg hjr]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hij : i.val = j.val
        · have hMi : M i j = S i j := by
            simp only [hMdef, Matrix.of_apply]
            rw [if_pos ⟨hij, by rw [hij]; omega⟩]
          rw [Matrix.sub_apply, hMi, sub_self]
          simp
        · have hMi : M i j = 0 := by
            simp only [hMdef, Matrix.of_apply]
            rw [if_neg (fun h => hij h.1)]
          rw [Matrix.sub_apply, hMi, hzeroS i j hij, sub_zero]
          simp
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun j _ => hcol j), ← Finset.sum_filter]
    apply Finset.sum_bij (fun i _ => i.val)
    · intro i hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
    · intro i _ j _ h
      exact Fin.ext h
    · intro j hj
      refine ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, ?_, rfl⟩
      simp [(Finset.mem_Ico.mp hj).1]
    · intro i hi
      rfl
  have hplat : truncSVD r U S V = Matrix.EckartYoungFrobenius.truncSVD X r :=
    Matrix.EckartYoungFrobenius.eq_truncSVD_of_frobenius_sub_sq_le X hgapAtlas
      hrankPlat (le_of_eq herr)
  ext Y
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro hY
    obtain ⟨hYmem, hYmin⟩ := hY
    have hYle : Y.rank ≤ r := hYmem
    have hYdist : ‖X - Y‖ ≤ ‖X - truncSVD r U S V‖ :=
      hYmin _ hrankPlat
    have hYsq : ‖X - Y‖ ^ 2 ≤ ∑ j ∈ Finset.Ico r m, σ j ^ 2 := by
      rw [← herr]
      exact pow_le_pow_left₀ (norm_nonneg _) hYdist 2
    have := Matrix.EckartYoungFrobenius.eq_truncSVD_of_frobenius_sub_sq_le X hgapAtlas hYle hYsq
    rw [← hplat] at this
    exact this
  · intro hYeq
    subst hYeq
    refine ⟨hrankPlat, fun w hw => ?_⟩
    have hlow : ∑ j ∈ Finset.Ico r m, σ j ^ 2 ≤ ‖X - w‖ ^ 2 :=
      Matrix.EckartYoungFrobenius.sum_sq_singularValues_le_frobenius_sub_sq X w hw
    have hsq : ‖X - truncSVD r U S V‖ ^ 2 ≤ ‖X - w‖ ^ 2 := by rw [herr]; exact hlow
    exact le_of_sq_le_sq hsq (norm_nonneg _)

end ProjLikeRetr.FixedRank

theorem solution {n m : ℕ} (r : ℕ) (hr : 0 < r) (X : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (hsvd : ProjLikeRetr.FixedRank.IsSVD X U S V) (hgap : ProjLikeRetr.FixedRank.sv X (r + 1) < ProjLikeRetr.FixedRank.sv X r) :
    {Y | RandomGradFree.Nonsmooth.IsMetricProjection (ProjLikeRetr.FixedRank.rankLeSet r) X Y} =
      {ProjLikeRetr.FixedRank.truncSVD r U S V} :=
  ProjLikeRetr.FixedRank.eckart_young_unique r hr X U S V hsvd hgap
