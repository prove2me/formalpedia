-- Prove2me | solution 1 for GlobalTheory.perfect_iff_traceFormDual_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:42:33.220055+00:00
-- url     : https://prove2.me/submissions/075bbbc9-be51-4b05-a814-5c76f9872838

import Mathlib
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Theorems.hex_93.hex_f5.Thm_GlobalTheory_exists_traceFormDual_eq
import Theorems.hex_bc.hex_50.Thm_GlobalTheory_eq_of_EFf_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing
open scoped nonZeroDivisors
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {G : Matrix (Fin r) (Fin r) E} {Λ Λ₁ Λ₂ : Submodule (𝓞 E) (Fin r → E)}
namespace GlobalTheory
theorem _root_.solution {ξ : E} (hξ : ξ ≠ 0) (hG : G.det ≠ 0)
    (hΛ : ReciprocityTheory.MultiplicativeHeights.IsLattice Λ) :
    ((∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, EFf ξ G x y = k) ∧
      ∀ φ : Λ →+ ℤ, ∃ x ∈ Λ, ∀ y : Λ, (φ y : ℚ) = EFf ξ G x y) ↔
    traceFormDual ξ G Λ = Λ := by
  constructor
  · rintro ⟨hint, hperf⟩
    refine le_antisymm (fun x hx => ?_) hint
    choose k hk using hx
    let φ : Λ →+ ℤ := AddMonoidHom.mk' (fun y => k y y.2) fun y y' => by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add, ← hk, ← hk, ← hk]
      exact map_add (traceFormBilin ξ G x) _ _
    obtain ⟨x', hx', h⟩ := hperf φ
    rw [eq_of_EFf_eq hξ hG hΛ (x := x) (x' := x') fun y hy => (hk y hy).trans (h ⟨y, hy⟩)]
    exact hx'
  · intro h
    refine ⟨fun x hx => ?_, fun φ => ?_⟩
    · rw [← h] at hx; exact hx
    · obtain ⟨x, hx, hφ⟩ := exists_traceFormDual_eq hξ hG hΛ φ
      exact ⟨x, h ▸ hx, hφ⟩
end GlobalTheory
