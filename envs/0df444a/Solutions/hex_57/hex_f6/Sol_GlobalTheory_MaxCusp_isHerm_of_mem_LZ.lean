-- Prove2me | solution 1 for GlobalTheory.MaxCusp.isHerm_of_mem_LZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:13:44.953713+00:00
-- url     : https://prove2.me/submissions/2b8e5560-6bd2-4f10-8971-93ba7f8606f5

import Mathlib
import Definitions.hex_0f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientSupportHolds
import Definitions.hex_45.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FixedPointImaginarySpan
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Theorems.hex_19.hex_5e.Thm_GlobalTheory_MaxCusp_isHerm_embH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution {g : ℕ} {b : X.Ψ → Fin d → Fin d → ℂ} (hb : b ∈ LZ X d g) : IsHerm b := by
  obtain ⟨β, hβ, -, rfl⟩ := hb
  exact isHerm_embH X hβ
end GlobalTheory.MaxCusp
