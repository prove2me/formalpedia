-- Prove2me | solution 1 for C0Semigroup.exists_exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:06.957282+00:00
-- url     : https://prove2.me/submissions/74b5d89d-af61-4034-8b2b-09ea5d83f38a

module
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
public import Theorems.hex_08.hex_d9.Thm_C0Semigroup_exists_bound_near_zero

set_option autoImplicit true
@[expose] public section
public section
open Filter Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
open C0Semigroup
variable (S : C0Semigroup 𝕜 X)
namespace C0Semigroup
theorem _root_.solution [CompleteSpace X] :
    ∃ ω ≥ 0, ∃ M ≥ 1, ∀ t, 0 ≤ t → ‖S.T t‖ ≤ M * Real.exp (ω * t) := by
  obtain ⟨τ, hτ, M, hM, hbound⟩ := S.exists_bound_near_zero
  have hMpos : 0 < M := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  -- `‖T (k τ)‖ ≤ M ^ k`, by induction on `k`
  have hpow : ∀ k : ℕ, ‖S.T (k * τ)‖ ≤ M ^ k := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul, S.T_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      have hk : ((k + 1 : ℕ) : ℝ) * τ = k * τ + τ := by push_cast; ring
      rw [hk, S.T_add (k * τ) τ (mul_nonneg (by positivity) hτ.le) hτ.le, pow_succ]
      calc ‖(S.T (k * τ)).comp (S.T τ)‖
          ≤ ‖S.T (k * τ)‖ * ‖S.T τ‖ := by apply ContinuousLinearMap.opNorm_comp_le
        _ ≤ M ^ k * M :=
          mul_le_mul ih (hbound τ hτ.le le_rfl) (norm_nonneg _) (pow_nonneg hMpos.le k)
  -- `ω := log M / τ`
  refine ⟨Real.log M / τ, div_nonneg hlogM hτ.le, M, hM, fun t ht => ?_⟩
  -- write `t = k τ + t'` with `k = ⌊t/τ⌋` and `t' ∈ [0, τ)`
  obtain ⟨k, hk_le, hk_lt⟩ : ∃ k : ℕ, (k : ℝ) ≤ t / τ ∧ t / τ < k + 1 :=
    ⟨⌊t / τ⌋₊, Nat.floor_le (div_nonneg ht hτ.le), Nat.lt_floor_add_one _⟩
  have h1 : (k : ℝ) * τ ≤ t := (le_div_iff₀ hτ).1 hk_le
  have h2 : t < (k + 1) * τ := (div_lt_iff₀ hτ).1 hk_lt
  -- `T t = T (k τ) ∘ T (t - k τ)`
  have hdec : S.T t = (S.T (k * τ)).comp (S.T (t - k * τ)) := by
    rw [← S.T_add (k * τ) (t - k * τ) (mul_nonneg (by positivity) hτ.le) (by linarith)]
    rw [show (k : ℝ) * τ + (t - k * τ) = t by ring]
  -- `‖T t‖ ≤ M ^ k * M`
  have h3 : ‖S.T t‖ ≤ M ^ k * M := by
    rw [hdec]
    calc ‖(S.T (k * τ)).comp (S.T (t - k * τ))‖
        ≤ ‖S.T (k * τ)‖ * ‖S.T (t - k * τ)‖ := by apply ContinuousLinearMap.opNorm_comp_le
      _ ≤ M ^ k * M :=
        mul_le_mul (hpow k) (hbound (t - k * τ) (by linarith) (by linarith))
          (norm_nonneg _) (pow_nonneg hMpos.le k)
  -- `M ^ k = exp (k log M) ≤ exp (ω t)` since `k ≤ t / τ`
  have h4 : M ^ k ≤ Real.exp (Real.log M / τ * t) := by
    calc M ^ k = Real.exp (Real.log M) ^ k := by rw [Real.exp_log hMpos]
      _ = Real.exp (k * Real.log M) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log M / τ * t) := by
        apply Real.exp_le_exp.2
        calc (k : ℝ) * Real.log M ≤ t / τ * Real.log M :=
              mul_le_mul_of_nonneg_right hk_le hlogM
          _ = Real.log M / τ * t := by ring
  calc ‖S.T t‖ ≤ M ^ k * M := h3
    _ ≤ Real.exp (Real.log M / τ * t) * M := mul_le_mul_of_nonneg_right h4 hMpos.le
    _ = M * Real.exp (Real.log M / τ * t) := mul_comm _ _
end C0Semigroup
