-- Prove2me | solution 1 for GlobalTheory.SymTieExists.exists_addChar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:54:28.022363+00:00
-- url     : https://prove2.me/submissions/fc2373ab-5b52-48bf-b919-6bfb514061a4

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSymmetricPositionLevel
import Definitions.hex_8e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAddChar
import Theorems.hex_86.hex_5b.Thm_GlobalTheory_SymTieExists_circle_roots
import Theorems.hex_1b.hex_3e.Thm_GlobalTheory_SymTieExists_hom_extend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymTieExists
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
variable {k : Type} [Field k] [ValuativeRel k] {F : Type} [CommRing F]
theorem solution (ϖ : kˣ) (hϖ : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) (r : 𝒪[k] →+* F) (hr : Function.Surjective r)
    (h0 : ∀ x : 𝒪[k], valuation k (x : k) < 1 → r x = 0) (α : AddChar F Circle) (hα : α ≠ 1) :
    ∃ ψ : AddChar k Circle, HasConductor ψ 1 ∧ ∀ x : 𝒪[k], ψ ((x : k) / ϖ) = α (r x) := by
  let i : 𝒪[k] →+ k := (AddMonoidHom.mulRight ((ϖ : k)⁻¹)).comp (𝒪[k]).subtype.toAddMonoidHom
  have hi : Function.Injective i := fun x y h => Subtype.ext (mul_right_cancel₀ (inv_ne_zero ϖ.ne_zero) h)
  obtain ⟨g, hg⟩ := hom_extend circle_roots i hi (α.toAddMonoidHom.comp r.toAddMonoidHom)
  have hv : ∀ x : 𝒪[k], AddChar.toAddMonoidHomEquiv.symm g ((x : k) / ϖ) = α (r x) := fun x => by
    rw [div_eq_mul_inv]
    exact congrArg Additive.toMul (hg x)
  have hϖ1 : valuation k (ϖ : k) < 1 := (hϖ _).2 le_rfl
  have hp : 0 < valuation k (ϖ : k) := by simp [zero_lt_iff]
  refine ⟨AddChar.toAddMonoidHomEquiv.symm g, fun x => ⟨fun h => ?_, fun h y hy => ?_⟩, hv⟩
  · by_contra hx
    rw [Units.val_one, map_one, not_le] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hxi : valuation k x⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
    have h2 := (hϖ _).1 hxi
    have h3 : valuation k (ϖ : k)⁻¹ ≤ valuation k x := by
      rw [map_inv₀] at h2 ⊢
      exact inv_le_of_inv_le₀ (by simp [zero_lt_iff, hx0]) h2
    refine hα (AddChar.ext _ _ fun t => ?_)
    obtain ⟨z, rfl⟩ := hr t
    rw [← hv z]
    refine h _ (le_trans ?_ h3)
    rw [div_eq_mul_inv, map_mul]
    exact mul_le_of_le_one_left' ((Valuation.mem_integer_iff _ _).1 z.2)
  · have hy1 : valuation k y ≤ 1 := by simpa using hy.trans h
    have hlt : valuation k (y * ϖ) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hy1) hϖ1
    have h4 := hv ⟨y * ϖ, (Valuation.mem_integer_iff _ _).2 hlt.le⟩
    rw [h0 _ hlt, AddChar.map_zero_eq_one] at h4
    simpa using h4
