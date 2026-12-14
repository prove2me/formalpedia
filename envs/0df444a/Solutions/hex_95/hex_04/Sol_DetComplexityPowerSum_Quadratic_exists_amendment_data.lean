-- Prove2me | solution 1 for DetComplexityPowerSum.Quadratic.exists_amendment_data
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:24:19.317171+00:00
-- url     : https://prove2.me/submissions/9182b3ec-5985-4e0c-9a2e-deb62e5dfd9b

import Mathlib
import Definitions.hex_9a.hex_1c.Def_PermanentCubic
import Definitions.hex_3f.hex_f8.Def_DetComplexityPowerSum_Quadratic_AmendedProxySystem
open OAI.PermanentBorder

open DetComplexityPowerSum.Quadratic

namespace P2M_95041049

/-- For `q ≠ 0` or `m = 0`, there is an `(m - 1) × m` matrix whose kernel is exactly `span {q}`. -/
theorem exists_matrix_ker_eq_span {m : ℕ} (q : Fin m → ℂ) (hq : q ≠ 0 ∨ m = 0) :
    ∃ Γ : Matrix (Fin (m - 1)) (Fin m) ℂ, LinearMap.ker Γ.mulVecLin = Submodule.span ℂ {q} := by
  set W : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ {q} with hW
  have hrank : Module.finrank ℂ ((Fin m → ℂ) ⧸ W) = Module.finrank ℂ (Fin (m - 1) → ℂ) := by
    rw [Submodule.finrank_quotient, Module.finrank_fin_fun, Module.finrank_fin_fun]
    rcases hq with hq | hq
    · rw [hW, finrank_span_singleton hq]
    · subst hq
      simp
  let e : ((Fin m → ℂ) ⧸ W) ≃ₗ[ℂ] (Fin (m - 1) → ℂ) := LinearEquiv.ofFinrankEq _ _ hrank
  let f : (Fin m → ℂ) →ₗ[ℂ] (Fin (m - 1) → ℂ) := e.toLinearMap ∘ₗ W.mkQ
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  simp only [f, LinearEquiv.ker_comp, Submodule.ker_mkQ]

end P2M_95041049

theorem solution {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (hn : 2 ≤ n)
    (hrep : affineMatrixPolynomial m M₀ M = powerSum n)
    (g h : Fin m → ℂ) (hgh : NormalizesKernels M₀ M g h) :
    ∃ (q : Fin m → ℂ) (Γ : Matrix (Fin (m - 1)) (Fin m) ℂ),
      IsAmendmentData M₀ M g h q Γ := by
  by_cases hg : g ≠ 0 ∨ m = 0
  · -- take `q = g`: every solution satisfies `gᵀ b = 1`
    obtain ⟨Γ, hΓ⟩ := P2M_95041049.exists_matrix_ker_eq_span g hg
    refine ⟨g, Γ, ?_, hΓ⟩
    intro a b c hmem
    have h1 : g ⬝ᵥ b = 1 := hmem.2.2.2.2.1
    rw [dotProduct_comm, h1]
    exact one_ne_zero
  · -- `g = 0` and `m ≥ 1`: the system has no solutions
    rw [not_or, not_not] at hg
    obtain ⟨hg0, hm⟩ := hg
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    let q : Fin m → ℂ := Pi.single ⟨0, hmpos⟩ 1
    have hq : q ≠ 0 := by
      intro hq0
      have := congrFun hq0 ⟨0, hmpos⟩
      simp [q] at this
    obtain ⟨Γ, hΓ⟩ := P2M_95041049.exists_matrix_ker_eq_span q (Or.inl hq)
    refine ⟨q, Γ, ?_, hΓ⟩
    intro a b c hmem
    have h1 : g ⬝ᵥ b = 1 := hmem.2.2.2.2.1
    rw [hg0, zero_dotProduct] at h1
    exact absurd h1 zero_ne_one
