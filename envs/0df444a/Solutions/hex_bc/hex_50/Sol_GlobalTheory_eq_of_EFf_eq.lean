-- Prove2me | solution 1 for GlobalTheory.eq_of_EFf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:41:16.861929+00:00
-- url     : https://prove2.me/submissions/3427075a-97f1-4860-b6b9-a78aae9a5897

import Mathlib
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Theorems.hex_90.hex_90.Thm_GlobalTheory_traceFormBilin_nondegenerate
import Theorems.hex_dd.hex_ad.Thm_GlobalTheory_exists_rat_basis_of_isLattice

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
theorem _root_.solution {ξ : E} (hξ : ξ ≠ 0) (hG : G.det ≠ 0) (hΛ : ReciprocityTheory.MultiplicativeHeights.IsLattice Λ)
    {x x' : Fin r → E} (h : ∀ y ∈ Λ, EFf ξ G x y = EFf ξ G x' y) : x = x' := by
  obtain ⟨n, b, hb⟩ := exists_rat_basis_of_isLattice hΛ
  apply LinearMap.ker_eq_bot.1 (traceFormBilin_nondegenerate hξ hG).ker_eq_bot
  refine b.ext fun i => h _ ?_
  have : b i ∈ Λ.restrictScalars ℤ := hb ▸ Submodule.subset_span ⟨i, rfl⟩
  exact this
end GlobalTheory
