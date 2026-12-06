-- Prove2me | solution 1 for FiniteEnergyPlane.exists_real_smul_of_add_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T21:24:16.03126+00:00
-- url     : https://prove2.me/submissions/8a61b98e-d9f2-4d33-8b48-6b32320a70a7

import Mathlib



namespace FiniteEnergyPlane

open scoped ContDiff

/-- In a frame `(Du, N)` and with a boundary plane `range De` spanned by `Du (iγ)` and `N 1`,
a vector `Du a + N b` lies in `range De` iff `a ∈ ℝ iγ` and `b ∈ ℝ`. -/
theorem krc_boundary_decomp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (De Du N : ℂ →L[ℝ] F) (hDe : Function.Injective De) (γ : ℂ) (hγ : γ ≠ 0)
    (hinj : ∀ a b : ℂ, Du a + N b = 0 → a = 0 ∧ b = 0)
    (hx : Du (Complex.I * γ) ∈ Set.range De) (hy : N 1 ∈ Set.range De)
    (a b : ℂ) (hab : Du a + N b ∈ Set.range De) :
    ∃ r s : ℝ, a = r • (Complex.I * γ) ∧ b = s • (1 : ℂ) := by
  obtain ⟨x₀, hx₀⟩ := hx
  obtain ⟨y₀, hy₀⟩ := hy
  obtain ⟨w, hw⟩ := hab
  have hIγ : Complex.I * γ ≠ 0 := mul_ne_zero Complex.I_ne_zero hγ
  have hli : LinearIndependent ℝ ![x₀, y₀] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 : Du (s • (Complex.I * γ)) + N (t • (1 : ℂ)) = 0 := by
      rw [map_smul, map_smul, ← hx₀, ← hy₀, ← map_smul, ← map_smul, ← map_add, hst, map_zero]
    obtain ⟨h1, h2⟩ := hinj _ _ h0
    refine ⟨?_, ?_⟩
    · rcases smul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hIγ
    · rcases smul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h one_ne_zero
  have hspan : Submodule.span ℝ (Set.range ![x₀, y₀]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [Complex.finrank_real_complex])
  have hwmem : w ∈ Submodule.span ℝ ({x₀, y₀} : Set ℂ) := by
    rw [show ({x₀, y₀} : Set ℂ) = Set.range ![x₀, y₀] by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union], hspan]
    trivial
  obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.1 hwmem
  have h0 : Du (a - r • (Complex.I * γ)) + N (b - s • (1 : ℂ)) = 0 := by
    have : De w = Du (r • (Complex.I * γ)) + N (s • (1 : ℂ)) := by
      rw [← hrs, map_add, map_smul, map_smul, hx₀, hy₀, map_smul, map_smul]
    rw [map_sub, map_sub]
    rw [hw] at this
    rw [sub_add_sub_comm, this, sub_self]
  obtain ⟨h1, h2⟩ := hinj _ _ h0
  exact ⟨r, s, sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (De Du N : ℂ →L[ℝ] F) (hDe : Function.Injective De) (γ : ℂ) (hγ : γ ≠ 0)
    (hinj : ∀ a b : ℂ, Du a + N b = 0 → a = 0 ∧ b = 0)
    (hx : Du (Complex.I * γ) ∈ Set.range De) (hy : N 1 ∈ Set.range De)
    (a b : ℂ) (hab : Du a + N b ∈ Set.range De) :
    ∃ r s : ℝ, a = r • (Complex.I * γ) ∧ b = s • (1 : ℂ) :=
  krc_boundary_decomp De Du N hDe γ hγ hinj hx hy a b hab
