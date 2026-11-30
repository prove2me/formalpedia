-- Prove2me | solution 1 for exists_eigen_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:35.979133+00:00
-- url     : https://prove2.me/submissions/09fc4a44-6ec2-438d-b425-f89578d62ed5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_82.hex_e3.Thm_exists_top_eigenvector

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace H]
theorem _root_.solution {T : H →L[ℝ] H} (hc : IsCompactOperator T)
    (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (n : ℕ) :
    ∃ (m : ℕ) (e : ℕ → H) (μ : ℕ → ℝ), m ≤ n ∧
      (∀ i < m, ∀ l < m, ⟪e i, e l⟫_ℝ = if i = l then 1 else 0) ∧
      (∀ i < m, T (e i) = μ i • e i ∧ 0 < μ i) ∧
      (∀ i < m, ∀ x, (∀ l < i, ⟪e l, x⟫_ℝ = 0) → ⟪T x, x⟫_ℝ ≤ μ i * ‖x‖ ^ 2) ∧
      (m < n → ∀ x, (∀ l < m, ⟪e l, x⟫_ℝ = 0) → ⟪T x, x⟫_ℝ ≤ 0) := by
  induction n with
  | zero => exact ⟨0, fun _ => 0, fun _ => 0, le_rfl, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨m, e, μ, hmn, horth, heig, hmax, hstop⟩ := ih
    rcases lt_or_eq_of_le hmn with hlt | rfl
    · exact ⟨m, e, μ, hmn.trans (Nat.le_succ n), horth, heig, hmax,
        fun _ => hstop hlt⟩
    -- the compression to the orthogonal complement of `e₀, …, e_{m-1}`
    set Q : H →L[ℝ] H := 1 - ∑ l ∈ Finset.range m, (innerSL ℝ (e l)).smulRight (e l) with hQ
    have hQapp : ∀ x, Q x = x - ∑ l ∈ Finset.range m, ⟪e l, x⟫_ℝ • e l := by
      intro x
      simp [hQ]
    have hQorth : ∀ x, ∀ k < m, ⟪e k, Q x⟫_ℝ = 0 := by
      intro x k hk
      rw [hQapp, inner_sub_right, inner_sum]
      simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single k]
      · rw [horth k hk k hk]; simp [real_inner_comm]
      · intro l hl hlk
        rw [horth k hk l (Finset.mem_range.1 hl), if_neg (Ne.symm hlk), mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 hk) h
    have hQfix : ∀ x, (∀ l < m, ⟪e l, x⟫_ℝ = 0) → Q x = x := by
      intro x hx
      rw [hQapp, Finset.sum_eq_zero fun l hl => by rw [hx l (Finset.mem_range.1 hl), zero_smul],
        sub_zero]
    have hTe : ∀ x, ∀ k < m, ⟪e k, T (Q x)⟫_ℝ = 0 := by
      intro x k hk
      rw [real_inner_comm, hs, (heig k hk).1, inner_smul_right, real_inner_comm, hQorth x k hk,
        mul_zero]
    set T' := T.comp Q
    have hsub : ∀ x, x - Q x = ∑ l ∈ Finset.range m, ⟪e l, x⟫_ℝ • e l := by
      intro x; rw [hQapp]; abel
    have hperp : ∀ x y, ⟪T (Q x), y - Q y⟫_ℝ = 0 := by
      intro x y
      rw [hsub, inner_sum]
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [inner_smul_right, ← real_inner_comm (T (Q x)) (e l), hTe x l (Finset.mem_range.1 hl),
        mul_zero]
    have hT'q : ∀ x y, ⟪T' x, y⟫_ℝ = ⟪T (Q x), Q y⟫_ℝ := by
      intro x y
      have : y = Q y + (y - Q y) := by abel
      simp only [T', ContinuousLinearMap.comp_apply]
      conv_lhs => rw [this]
      rw [inner_add_right, hperp, add_zero]
    have hs' : ∀ x y, ⟪T' x, y⟫_ℝ = ⟪x, T' y⟫_ℝ := by
      intro x y
      rw [hT'q, real_inner_comm (T' y) x, hT'q, hs, real_inner_comm]
    have hc' : IsCompactOperator T' := hc.comp_clm Q
    by_cases hpos : ∃ y, 0 < ⟪T' y, y⟫_ℝ
    · obtain ⟨y₀, hy₀⟩ := hpos
      obtain ⟨M, hM, x, hx1, hTx, hle⟩ := exists_top_eigenvector hc' hs' hy₀
      have hxperp : ∀ k < m, ⟪e k, x⟫_ℝ = 0 := by
        intro k hk
        have hx : x = M⁻¹ • T' x := by
          rw [hTx, smul_smul, inv_mul_cancel₀ hM.ne', one_smul]
        rw [hx, inner_smul_right]
        simp only [T', ContinuousLinearMap.comp_apply]
        rw [hTe x k hk, mul_zero]
      have hQx : Q x = x := hQfix x hxperp
      refine ⟨m + 1, Function.update e m x, Function.update μ m M, le_rfl, ?_, ?_, ?_, by simp⟩
      · intro i hi l hl
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl <;>
          rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | rfl
        · rw [Function.update_of_ne hi'.ne, Function.update_of_ne hl'.ne]; exact horth i hi' l hl'
        · rw [Function.update_of_ne hi'.ne, Function.update_self, hxperp i hi', if_neg hi'.ne]
        · rw [Function.update_self, Function.update_of_ne hl'.ne, real_inner_comm,
            hxperp l hl', if_neg hl'.ne']
        · rw [Function.update_self, real_inner_self_eq_norm_sq, hx1]; simp
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · rw [Function.update_of_ne hi'.ne, Function.update_of_ne hi'.ne]; exact heig i hi'
        · rw [Function.update_self, Function.update_self]
          refine ⟨?_, hM⟩
          rw [← hTx]; simp only [T', ContinuousLinearMap.comp_apply, hQx]
      · intro i hi z hz
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · rw [Function.update_of_ne hi'.ne]
          exact hmax i hi' z fun l hl => by
            have := hz l hl; rwa [Function.update_of_ne (hl.trans hi').ne] at this
        · rw [Function.update_self]
          have hz' : ∀ l < i, ⟪e l, z⟫_ℝ = 0 := fun l hl => by
            have := hz l hl; rwa [Function.update_of_ne hl.ne] at this
          have := hle z
          simp only [T', ContinuousLinearMap.comp_apply, hQfix z hz'] at this
          exact this
    · push_neg at hpos
      refine ⟨m, e, μ, Nat.le_succ m, horth, heig, hmax, fun _ z hz => ?_⟩
      have := hpos z
      simp only [T', ContinuousLinearMap.comp_apply, hQfix z hz] at this
      exact this
