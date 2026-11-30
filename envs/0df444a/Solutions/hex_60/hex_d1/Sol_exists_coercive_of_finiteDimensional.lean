-- Prove2me | solution 1 for exists_coercive_of_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:10.606662+00:00
-- url     : https://prove2.me/submissions/93e15c52-a565-47cb-9a6d-a1cbcfff689c

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_e7.hex_61.Thm_norm_real_inv_norm_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution (K₀ : Submodule ℂ E) [FiniteDimensional ℂ K₀]
    {L₀ : E →L[ℂ] E} (hL : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L₀ v⟫_ℂ) :
    ∃ lam > 0, ∀ k ∈ K₀, lam * ‖k‖ ^ 2 ≤ RCLike.re ⟪k, L₀ k⟫_ℂ := by
  have hscale : ∀ (c : ℝ) (k : E), RCLike.re ⟪(c : ℂ) • k, L₀ ((c : ℂ) • k)⟫_ℂ =
      c ^ 2 * RCLike.re ⟪k, L₀ k⟫_ℂ := by
    intro c k
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]
    ring
  by_cases hK : K₀ = ⊥
  · refine ⟨1, one_pos, fun k hk => ?_⟩
    rw [hK, Submodule.mem_bot] at hk
    simp [hk]
  haveI : Nontrivial K₀ := Submodule.nontrivial_iff_ne_bot.2 hK
  let f : K₀ → ℝ := fun k => RCLike.re ⟪(k : E), L₀ k⟫_ℂ
  have hf : Continuous f := by fun_prop
  obtain ⟨k₀, hk₀, hmin⟩ := (isCompact_sphere (0 : K₀) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hf.continuousOn
  have hk₀n : ‖(k₀ : E)‖ = 1 := by simpa using hk₀
  refine ⟨f k₀, hL _ (by intro h; rw [h, norm_zero] at hk₀n; exact zero_ne_one hk₀n), ?_⟩
  intro k hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hkn : 0 < ‖k‖ := norm_pos_iff.2 hk0
  set kk : K₀ := ⟨((‖k‖⁻¹ : ℝ) : ℂ) • k, K₀.smul_mem _ hk⟩
  have hkk : kk ∈ sphere (0 : K₀) 1 := by
    rw [mem_sphere_zero_iff_norm, Submodule.coe_norm]
    exact norm_real_inv_norm_smul hk0
  have h1 : f k₀ ≤ f kk := hmin hkk
  have h2 : f kk = (‖k‖⁻¹) ^ 2 * RCLike.re ⟪k, L₀ k⟫_ℂ := hscale _ k
  rw [h2, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  exact h1
