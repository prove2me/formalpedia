-- Prove2me | solution 1 for finrank_le_card_of_approx_eigen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:39.792203+00:00
-- url     : https://prove2.me/submissions/8972416d-b2a6-428f-87ec-4620c93fab92

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {n : ℕ} (hn : finrank ℂ F = n)
    (e : OrthonormalBasis (Fin n) ℂ F) (W : F →L[ℂ] F) (z : Fin n → ℂ)
    (he : ∀ k, W (e k) = z k • e k) (c : ℂ) {ε : ℝ} (Y : Submodule ℂ F)
    (hY : ∀ y ∈ Y, ‖(W - c • 1) y‖ ≤ ε * ‖y‖) :
    finrank ℂ Y ≤ (Finset.univ.filter fun k => ‖z k - c‖ ≤ ε).card := by
  classical
  by_contra hcon
  push_neg at hcon
  set B := Finset.univ.filter fun k => ε < ‖z k - c‖ with hB
  have hS : finrank ℂ (Submodule.span ℂ (e '' (B : Set (Fin n)))) = B.card := by
    rw [Set.image_eq_range, finrank_span_eq_card]
    · simp
    · exact (e.orthonormal.linearIndependent).comp _ Subtype.val_injective
  set S : Submodule ℂ F := Submodule.span ℂ (e '' (B : Set (Fin n))) with hSdef
  have hBc : B.card + (Finset.univ.filter fun k => ‖z k - c‖ ≤ ε).card = n := by
    rw [hB, ← Finset.card_union_of_disjoint]
    · convert Finset.card_fin n
      ext k; simp [lt_or_ge]
    · rw [Finset.disjoint_filter]; intro k _ h1 h2; linarith
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq Y S
  have hle := Submodule.finrank_le (Y ⊔ S)
  have hinf : Y ⊓ S ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsup
    omega
  obtain ⟨y, hyYS, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  have hSorth : ∀ k, k ∉ B → ∀ x ∈ S, ⟪e k, x⟫_ℂ = 0 := by
    intro k hk x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hne : k ≠ i := fun h => by subst h; exact hk hi
      exact e.orthonormal.2 hne
    | zero => simp
    | add x w _ _ hx hw => simp [hx, hw]
    | smul a x _ hx => simp [hx]
  have hyS : ∀ k, k ∉ B → ⟪e k, y⟫_ℂ = 0 := fun k hk => hSorth k hk y hyYS.2
  have hcoord : ∀ k, ⟪e k, (W - c • 1) y⟫_ℂ = (z k - c) * ⟪e k, y⟫_ℂ := by
    intro k
    have : (W - c • 1) y = ∑ j, (⟪e j, y⟫_ℂ * (z j - c)) • e j := by
      conv_lhs => rw [← e.sum_repr' y]
      simp only [map_sum, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, he, mul_sub, sub_smul, smul_sub, smul_smul]
    rw [this, e.orthonormal.inner_right_fintype]; ring
  have h1 := hY y hyYS.1
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hε : 0 ≤ ε := by
    by_contra h
    push_neg at h
    have : ε * ‖y‖ < 0 := mul_neg_of_neg_of_pos h hpos
    linarith [norm_nonneg ((W - c • 1) y)]
  have key : ε ^ 2 * ‖y‖ ^ 2 < ‖(W - c • 1) y‖ ^ 2 := by
    rw [← e.sum_sq_norm_inner_right y, ← e.sum_sq_norm_inner_right, Finset.mul_sum]
    obtain ⟨k₀, hk₀⟩ : ∃ k, ⟪e k, y⟫_ℂ ≠ 0 := by
      by_contra h; push_neg at h
      exact hy0 (by rw [← e.sum_repr' y]; simp [h])
    apply Finset.sum_lt_sum
    · intro k _
      rw [hcoord, norm_mul, mul_pow]
      by_cases hk : k ∈ B
      · gcongr; exact (Finset.mem_filter.1 hk).2.le
      · simp [hyS k hk]
    · refine ⟨k₀, Finset.mem_univ _, ?_⟩
      have hk₀B : k₀ ∈ B := by by_contra h; exact hk₀ (hyS k₀ h)
      rw [hcoord, norm_mul, mul_pow]
      have := (Finset.mem_filter.1 hk₀B).2
      have h2 : 0 < ‖⟪e k₀, y⟫_ℂ‖ ^ 2 := by positivity
      gcongr
  have : ‖(W - c • 1) y‖ ^ 2 ≤ (ε * ‖y‖) ^ 2 := by gcongr
  nlinarith
