-- Prove2me | solution 1 for le_eigenvalues_of_subspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:05:29.228633+00:00
-- url     : https://prove2.me/submissions/6a74b443-1e53-492e-876f-ad410cd03ebf

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d5.hex_c4.Thm_re_inner_eq_sum_of_eigenbasis

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T : F →ₗ[ℂ] F}
theorem _root_.solution (hT : T.IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n)
    (S : Submodule ℂ F) (hS : k.1 < finrank ℂ S) (c : ℝ)
    (h : ∀ x ∈ S, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) : c ≤ hT.eigenvalues hn k := by
  set b := hT.eigenvectorBasis hn
  set ν := hT.eigenvalues hn
  -- the map recording the first `k` coordinates
  let f : S →ₗ[ℂ] (Fin k.1 → ℂ) :=
    { toFun := fun x j => ⟪b ⟨j.1, j.2.trans k.2⟩, (x : F)⟫_ℂ
      map_add' := fun x y => by ext j; simp
      map_smul' := fun a x => by ext j; simp }
  have hker : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hS)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hcoord : ∀ j : Fin n, j < k → ⟪b j, (x : F)⟫_ℂ = 0 := by
    intro j hj
    have := congr_fun (LinearMap.mem_ker.mp hx) ⟨j.1, hj⟩
    simpa [f] using this
  have hxne : (x : F) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hq := re_inner_eq_sum_of_eigenbasis hT b ν (fun i => by simp [b, ν]) (x : F)
  have hupper : RCLike.re ⟪(x : F), T x⟫_ℂ ≤ ν k * ‖(x : F)‖ ^ 2 := by
    rw [hq, ← b.sum_sq_norm_inner_right (x : F), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases lt_or_ge j k with hj | hj
    · simp [hcoord j hj]
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hj) (by positivity)
  have hpos : 0 < ‖(x : F)‖ ^ 2 := by positivity
  have := (h x x.2).trans hupper
  exact le_of_mul_le_mul_right this hpos
