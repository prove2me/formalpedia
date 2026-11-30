-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.BS.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:37:46.700871+00:00
-- url     : https://prove2.me/submissions/c52a2925-86a7-4024-918a-50b50eb00d31

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_a5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
universe w
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.AlmostFinite
namespace BS
theorem _root_.solution {c : R} {M : Type w} [AddCommGroup M] [Module R M] (N : Submodule R M)
    (h₁ : BS c N) (h₂ : BS c (M ⧸ N)) : BS c M := by
  obtain ⟨k₁, t₁, s₁⟩ := h₁
  obtain ⟨k₂, t₂, s₂⟩ := h₂
  have key : ∀ (y : M) (n : ℕ), c ^ n • y ∈ N → c ^ k₂ • y ∈ N := by
    intro y n hy
    have h0 : c ^ n • (N.mkQ y) = 0 := by
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero N).2 hy
    have h1 := t₂ _ _ h0
    rw [← map_smul] at h1
    exact (Submodule.Quotient.mk_eq_zero N).1 h1
  refine ⟨k₁ + k₂, ?_, ?_⟩
  · intro x n hx
    have hm : c ^ k₂ • x ∈ N := key x n (by rw [hx]; exact N.zero_mem)
    have h0 : c ^ n • (⟨_, hm⟩ : N) = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_smul, Submodule.coe_zero]
      rw [smul_comm, hx, smul_zero]
    have h1 := congrArg Subtype.val (t₁ _ _ h0)
    simp only [Submodule.coe_smul, Submodule.coe_zero] at h1
    rw [pow_add, mul_smul, h1]
  · intro x hx
    have hx2 : c ^ k₂ • x ∈ N := by
      have h0 : c ^ k₂ • N.mkQ x = 0 := s₂ _ (fun m => by
        obtain ⟨y, hy⟩ := hx m
        exact ⟨N.mkQ y, by rw [hy, map_smul]⟩)
      rw [← map_smul] at h0
      exact (Submodule.Quotient.mk_eq_zero N).1 h0
    have hw : ∀ n : ℕ, ∃ w : N, x = c ^ n • (w : M) := by
      intro n
      obtain ⟨y, hy⟩ := hx (n + k₂)
      have hy2 : c ^ k₂ • y ∈ N := by
        refine key y (k₂ + (n + k₂)) ?_
        rw [pow_add, mul_smul, ← hy]
        exact hx2
      exact ⟨⟨_, hy2⟩, by rw [hy, pow_add, mul_smul]⟩
    obtain ⟨w₀, hw₀⟩ := hw 0
    have hxN : x ∈ N := by
      rw [hw₀]; simp
    have h1 := congrArg Subtype.val (s₁ ⟨x, hxN⟩ (fun n => by
      obtain ⟨w, hw'⟩ := hw n
      exact ⟨w, Subtype.ext (by simpa using hw')⟩))
    simp only [Submodule.coe_smul, Submodule.coe_zero] at h1
    rw [add_comm, pow_add, mul_smul, h1, smul_zero]
end BS
end GlobalTheory.CompanionTheory.AlmostFinite
