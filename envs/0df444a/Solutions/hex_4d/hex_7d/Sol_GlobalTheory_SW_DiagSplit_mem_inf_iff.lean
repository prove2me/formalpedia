-- Prove2me | solution 1 for GlobalTheory.SW.DiagSplit.mem_inf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:28:37.645423+00:00
-- url     : https://prove2.me/submissions/3261c2fd-d55d-4af5-b081-69fbb5b3daa8

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Theorems.hex_54.hex_6f.Thm_GlobalTheory_SW_DiagSplit_pair_add_right
import Theorems.hex_c7.hex_8a.Thm_GlobalTheory_SW_DiagSplit_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DiagSplit
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
variable [IsCMField E]
variable (X : Data E r)
variable {X}
namespace GlobalTheory.SW.DiagSplit
theorem _root_.solution {L₁ L₂ : Lt E r} (h₁ : SelfD X L₁) (h₂ : SelfD X L₂) (x : Fin r → E) :
    (x ∈ L₁ ∧ x ∈ L₂) ↔ ∀ y ∈ L₁ ⊔ L₂, pair (x ᵥ* skew X) y ∈ intTr E := by
  constructor
  · rintro ⟨hx₁, hx₂⟩ y hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    rw [pair_add_right]
    exact add_mem ((mem_iff h₁ x).mp hx₁ y₁ hy₁) ((mem_iff h₂ x).mp hx₂ y₂ hy₂)
  · intro h
    exact ⟨(mem_iff h₁ x).mpr fun y hy => h y (Submodule.mem_sup_left hy),
      (mem_iff h₂ x).mpr fun y hy => h y (Submodule.mem_sup_right hy)⟩
end GlobalTheory.SW.DiagSplit
