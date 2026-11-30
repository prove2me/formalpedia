-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.afg_separated_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:07:19.015626+00:00
-- url     : https://prove2.me/submissions/bb1f1871-4f67-4b62-b485-2c7cd3143724

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_a5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion
import Theorems.hex_54.hex_94.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_of_pow
import Theorems.hex_d9.hex_81.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_of_submodule
import Theorems.hex_f9.hex_44.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_of_finite
import Theorems.hex_fc.hex_2a.Thm_GlobalTheory_CompanionTheory_AlmostFinite_limit_of_cauchy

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
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (I : Ideal R) (c : R), I.FG → IsNilpotent I → I.IsPrime →
    (∀ x y : R, x ∈ Ideal.span {y} ⊔ I ∨ y ∈ Ideal.span {x} ⊔ I) → (∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I) →
    IsPrecomplete (Ideal.span {c}) R → (∀ x : R, (∀ n : ℕ, x ∈ Ideal.span {c ^ n} ⊔ I) → x ∈ I) →
    ∀ (M : Type 1) [AddCommGroup M] [Module R M], AFG c M → ∃ k : ℕ,
      (∀ (x : M) (n : ℕ), c ^ n • x = 0 → c ^ k • x = 0) ∧ (∀ x : M, (∀ n : ℕ, ∃ y, x = c ^ n • y) → c ^ k • x = 0) ∧
      ∀ x : ℕ → M, (∀ n, ∃ y, x (n + 1) - x n = c ^ n • y) → ∃ z : M, ∀ n, ∃ y, z - c ^ k • x n = c ^ n • y := by
  intro R _ I c hfg hnil hprime _ hv hpre hsep M _ _ hM
  obtain ⟨a, N, hN, hx⟩ := hM
  obtain ⟨s, hs⟩ := hnil
  have hBS : BS c M := by
    by_cases hc : c ∈ I
    · refine BS.of_pow s (fun x => ?_)
      have h0 : c ^ s ∈ I ^ s := Ideal.pow_mem_pow hc s
      rw [hs] at h0
      have h1 : c ^ s = 0 := h0
      simp [h1]
    · refine BS.of_submodule N a hx ?_
      refine BS.of_finite hfg hprime hc hv hsep s _ (Module.Finite.iff_fg.2 hN) (fun r hr y => ?_)
      rw [hs] at hr
      have h1 : r = 0 := hr
      simp [h1]
  obtain ⟨k, ht, hd⟩ := hBS
  refine ⟨k + a, ?_, ?_, ?_⟩
  · intro x n h
    rw [add_comm, pow_add, mul_smul, ht x n h, smul_zero]
  · intro x h
    rw [add_comm, pow_add, mul_smul, hd x h, smul_zero]
  · intro x h
    obtain ⟨z, hz⟩ := limit_of_cauchy hpre N hN a hx x h
    refine ⟨c ^ k • z, fun n => ?_⟩
    obtain ⟨y, hy⟩ := hz n
    refine ⟨c ^ k • y, ?_⟩
    rw [pow_add, mul_smul, ← smul_sub, hy, smul_comm]
end GlobalTheory.CompanionTheory.AlmostFinite
