-- Prove2me | solution 1 for TarskiBootstrap.Dimensional.perron_unit_vector
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:13:14.149102+00:00
-- url     : https://prove2.me/submissions/dc65e258-a2a5-4e02-afbf-ef0c6f7ece92

import Mathlib

open scoped Matrix RealInnerProductSpace

lemma TBBP_symm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ n) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, y⟫ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

/-- absolute value vector -/
noncomputable def TBBP_abs {S : Type*} (z : EuclideanSpace ℝ S) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 (fun i => |z i|)

lemma TBBP_abs_norm {S : Type*} [Fintype S] (z : EuclideanSpace ℝ S) : ‖TBBP_abs z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [TBBP_abs]

lemma TBBP_abs_quad {S : Type*} [Fintype S] [DecidableEq S] (Γ : Matrix S S ℝ)
    (hnonneg : ∀ f g, 0 ≤ Γ f g) (z : EuclideanSpace ℝ S) :
    |⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ z⟫| ≤
      ⟪TBBP_abs z, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ (TBBP_abs z)⟫ := by
  rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, TBBP_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hnonneg i j)]

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (Γ : Matrix S S ℝ) (hsymm : Γ.IsSymm) (hnonneg : ∀ f g, 0 ≤ Γ f g) :
    ∃ v : EuclideanSpace ℝ S, (∀ f, 0 ≤ v f) ∧ ‖v‖ = 1 ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ • v := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) Γ with hTdef
  have hTs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫ := fun x y => TBBP_symm Γ hsymm x y
  set φ : EuclideanSpace ℝ S → ℝ := fun z => ⟪z, T z⟫ with hφ
  have hcont : Continuous φ := continuous_id.inner T.continuous
  obtain ⟨i0⟩ := ‹Nonempty S›
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ S) 1).Nonempty :=
    ⟨EuclideanSpace.single i0 1, by simp⟩
  obtain ⟨u0, hu0s, hu0max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ S) 1).exists_isMaxOn hne hcont.continuousOn
  set u := TBBP_abs u0
  have hu0n : ‖u0‖ = 1 := by simpa using hu0s
  have hun : ‖u‖ = 1 := by rw [TBBP_abs_norm, hu0n]
  have hus : u ∈ Metric.sphere (0 : EuclideanSpace ℝ S) 1 := by simpa using hun
  have hφabs : ∀ z, |φ z| ≤ φ (TBBP_abs z) := fun z => TBBP_abs_quad Γ hnonneg z
  have humax : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ S) 1, |φ z| ≤ φ u := by
    intro z hz
    have hzs : TBBP_abs z ∈ Metric.sphere (0 : EuclideanSpace ℝ S) 1 := by
      have : ‖z‖ = 1 := by simpa using hz
      simpa [TBBP_abs_norm] using this
    have h1 := hu0max hzs
    have h2 := hφabs u0
    simp only [Set.mem_setOf_eq] at h1
    linarith [hφabs z, le_abs_self (φ u0)]
  have hquad : ∀ z, φ z ≤ ‖T‖ * ‖z‖ ^ 2 := by
    intro z
    calc φ z ≤ ‖z‖ * ‖T z‖ := real_inner_le_norm _ _
      _ ≤ ‖z‖ * (‖T‖ * ‖z‖) := mul_le_mul_of_nonneg_left (T.le_opNorm z) (norm_nonneg _)
      _ = ‖T‖ * ‖z‖ ^ 2 := by ring
  have hφu_le : φ u ≤ ‖T‖ := by have := hquad u; rw [hun] at this; simpa using this
  have hφu_ge : ‖T‖ ≤ φ u := by
    have hsym : (T : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S).IsSymmetric :=
      fun x y => hTs x y
    rw [T.norm_eq_iSup_rayleighQuotient hsym]
    refine ciSup_le fun x => ?_
    by_cases hx : x = 0
    · subst hx
      simp only [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
      exact (abs_nonneg _).trans (humax u hus)
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set y := ‖x‖⁻¹ • x
      have hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ S) 1 := by
        simp [y, norm_smul, hxpos.ne']
      have hry : T.rayleighQuotient x = φ y := by
        simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
          RCLike.re_to_real, φ, y, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        rw [real_inner_comm]
        field_simp
      rw [hry]; exact humax y hy
  have hφu : φ u = ‖T‖ := le_antisymm hφu_le hφu_ge
  -- eigenvector via the quadratic argument
  refine ⟨u, fun f => abs_nonneg _, hun, ?_⟩
  set μ := ‖T‖
  set r := T u - μ • u
  have hexp : ∀ s : ℝ, φ (u + s • r) = φ u + 2 * s * ⟪r, T u⟫ + s ^ 2 * φ r := by
    intro s
    simp only [φ, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [← hTs u r, real_inner_comm (T u) r]
    ring
  have hnexp : ∀ s : ℝ, ‖u + s • r‖ ^ 2 = 1 + 2 * s * ⟪r, u⟫ + s ^ 2 * ‖r‖ ^ 2 := by
    intro s
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [real_inner_self_eq_norm_sq u, hun, real_inner_comm u r]
    ring
  have hc : ⟪r, T u⟫ - μ * ⟪r, u⟫ = ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [r, inner_sub_right, inner_smul_right]
  set c := ‖r‖ ^ 2
  set K := μ * ‖r‖ ^ 2 - φ r
  have hK : 0 ≤ K := by have := hquad r; simp only [K]; linarith
  have hs : ∀ s : ℝ, 2 * s * c ≤ s ^ 2 * K := by
    intro s
    have h := hquad (u + s • r)
    rw [hexp, hnexp, hφu] at h
    have : 2 * s * c = 2 * s * ⟪r, T u⟫ - μ * (2 * s * ⟪r, u⟫) := by rw [← hc]; ring
    simp only [K]
    nlinarith
  have hc0 : c = 0 := by
    have h := hs (c / (K + 1))
    have hK1 : 0 < K + 1 := by linarith
    have hcn : 0 ≤ c := by positivity
    have : c ^ 2 * (K + 2) ≤ 0 := by
      have e : 2 * (c / (K + 1)) * c * (K + 1) ^ 2 ≤ (c / (K + 1)) ^ 2 * K * (K + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right h (by positivity)
      have e1 : 2 * (c / (K + 1)) * c * (K + 1) ^ 2 = 2 * c ^ 2 * (K + 1) := by
        field_simp
      have e2 : (c / (K + 1)) ^ 2 * K * (K + 1) ^ 2 = c ^ 2 * K := by
        field_simp
      nlinarith
    nlinarith [sq_nonneg c]
  have hr0 : r = 0 := by
    have : ‖r‖ = 0 := by
      have : ‖r‖ ^ 2 = 0 := hc0
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    exact norm_eq_zero.mp this
  exact sub_eq_zero.mp hr0
